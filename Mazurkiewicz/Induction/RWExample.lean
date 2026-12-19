import Mazurkiewicz.Induction.Decide.Terms
import Mazurkiewicz.Induction.Remarks
import Mazurkiewicz.Induction.MonoExample

/-!
# The reader/writer program: states, terms, certificates, what `h` forgets

`induction-popl`, `concepts.tex`, the examples on the program `P^rw` (`Mono.rw`,
`Induction/MonoExample.lean`), for plain programs under SC:

* ex:states (sec:states): both threads of `P^rw` have a single local state
  (`RW.rw_single_state`, `RW.rw_card_state`); the sequential program
  `p(u) = W(x,|u|)` (`RW.lenProg`) is not finite-state
  (`RW.lenProg_infinite`), and `u ≈_p u'` iff `|u| = |u'|`
  (`RW.lenProg_futEq_iff`).
* ex:rw-terms (sec:terms): all terms over the threads of `P^rw` are valid
  (`RW.rw_valid`); the table of the six terms with two `W` and two `R` and
  their `(f(1), f(2))` (`RW.rw_terms_table`); `valt` is not injective: with a
  second reader thread, `R₂R₃` and `R₃R₂` denote the same graph
  (`RW.rw3`, `RW.rw3_not_injective`).
* ex:rw-cert (sec:certificates): the one-state certificate with
  `γ(q) = Exec_SC(P^rw) \ Bad^rw` (`RW.BadRW`, `RW.certRW`) is a certificate of
  safety (`RW.certRW_safety`, `RW.rw_safe_badRW`) and is exact
  (`RW.certRW_exact`); the certificate with "every read reads from `init`"
  (`RW.gammaInit`) fails (C2) at `a = R`, `G = valt(W)` (`RW.rw_cert_wrong`),
  and no one-state certificate has that concretization, whatever `δ`
  (`RW.rw_no_cert_init`).
* ex:rw-history (sec:certificates): `valt(RW)` and `valt(WR)` have the same
  configuration, the first is in `Bad^old` (`RW.BadOld`), the second not
  (`RW.rw_history`); so `Bad^old` cannot be checked on configurations
  (`RW.badOld_not_confDetermined`, with `ConfDetermined` of
  `Induction/Remarks.lean`).
* rem:forgets (sec:sc), the concrete part (a): `P^rw` has infinitely many
  reachable graphs (`RW.rw_greach_infinite`) and exactly two reachable
  configurations, those with `μ(x) ∈ {0, 1}` (`RW.rw_opReach_eq`,
  `RW.rw_opReach_ncard`). The general part is in `Induction/Remarks.lean`.
* ex:rw-fix (sec:fixpoint), the case `n = m = 2`: the reachable graphs with two
  reads and two writes have exactly the six vectors `(f_G(1), f_G(2))` of the
  text (`RW.rw_six_check`, by evaluation in the kernel, and `RW.rw_six`).
* `sc_cycle3`: a `fr;rf;po` 3-cycle is impossible under SC (a helper, used for
  `RW.execSC_not_badRW`).

Concrete facts are proved by `decide +kernel` on configurations computed by
`valtCfg` (`Induction/Decide/Terms.lean`), transferred to graphs by
`valt_eq_valtCfg`.

How the text is read here, and where the Lean statements are weaker or more
restricted than the paper's.

* As in `Induction/MonoExample.lean`: threads `1`, `2` of the paper are `0`,
  `1`; the location `x` is `0`; `Tid`, `Loc`, `Val` are `ℕ` and `0`, `1` are the
  values. Reads are numbered from `0`: the paper's `f_G(i)` is `fsrc G (i-1)`,
  and `fvec G` is the vector `(f_G(1), …, f_G(n))`; `f_G(i) = 0` for `init`
  and `j` for the write `w_j`.
* A term is a list of thread identifiers whose head is the *last* step: the
  paper's string `RRWW` (execution order, `W = 0`, `R = 1`) is the list
  `[0, 0, 1, 1]`, the string reversed; `valt(RW)` is `valt rw [0, 1]`.
* ex:states: "both threads" is stated for every thread identifier `t : ℕ`
  (identifiers outside the program have one state too). `x = 0`.
* ex:rw-terms: terms are lists over all of `ℕ`; "all terms are valid" holds
  for terms over the program's threads only (a symbol outside `P.threads` has
  no value, `Induction/MaxStep.lean`). `RW.rw3` is `P^rw` with a third thread
  `2` that reads `x` forever; the paper's `R₂`, `R₃` are the symbols `1`, `2`.
* ex:rw-fix: only the case `n = m = 2` is here. The graphs counted are the
  reachable graphs with two reads and two writes (and `init`), not full
  executions (`P^rw` never stops); graphs are equal when their events, `rf`
  and `co` are (the insertion order is forgotten). The "six graphs" are stated
  through their vectors `fvec` (graphs have no decidable equality):
  `RW.rw_six` says there are exactly six vectors. That there are exactly six
  graphs is not stated as a theorem here; it follows from `RW.rw_six_check`
  (the six enumerated entries have six different vectors) with the
  completeness of the enumeration (`mem_layerC_abs`). The Claim, the
  determination by
  `co` and `f_G`, the count `binom(n+m, n)` (which gives six for
  `n = m = 2` as a theorem, `RW.rw_count 2 2`), `|F^N(∅)| = 2^N − 1` and the
  non-stabilisation are in `Induction/RWCount.lean`.
* ex:rw-cert: the paper discharges (C2) action by action: for `a = W` the step
  adds no read, no `rf` edge, and only `co` pairs ending in the new write,
  which no read reads from; for `a = R` the new read reads from `comax_x(G)`,
  which is `co`-maximal, and pairs of earlier reads are unchanged. Here (C2)
  is discharged globally: the successor is in `Exec_SC(P^rw)`
  (`MStep.execSC_right`) and no graph of `Exec_SC(P^rw)` is in `Bad^rw`
  (`RW.execSC_not_badRW`: a bad pair gives the 3-cycle `fr;rf;po` of the
  Claim's (⇒) argument, `sc_cycle3`). This is the paper's sentence "by the
  Claim, `Exec_SC(P^rw) ∩ Bad^rw = ∅`", proved directly. The statements are
  the paper's. `γ'(q)` reads "every read reads from `init`" as
  `G.rf r = some init` for every read event `r` of `G`.
  `RW.rw_no_cert_init` is stronger than the text: no `δ` at all gives a
  certificate on the one-state carrier `Unit` with concretization `γ'`. It
  does not quantify over other carriers of summaries.
* ex:rw-history: the configuration is `conf` (`Induction/Interleave.lean`);
  "not a union of classes of the kernel of `h`" is stated as
  `¬ ConfDetermined rw BadOld`, equivalent by `confDetermined_iff`.
  `ConfDetermined` is extensional representability on the reachable graphs,
  not decidability.
* rem:forgets (a): "two configurations" is `ncard = 2` of the set of reachable
  configurations of the interleaving semantics (`OpReach`, equal to the image
  of `h` on the reachable graphs by `conf_reach`); the two are described
  explicitly with the initial local states and the memories `μ_P` and
  `μ_P[x ↦ 1]`. (b) and (c) are the general part (`Induction/Remarks.lean`);
  (d) is prose.
-/

namespace Trust

open Program

/-- A `fr;rf;po` 3-cycle is impossible under SC. -/
theorem sc_cycle3 {G : Graph} (hc : SC.cons G) {a b c : Ev}
    (h1 : G.frRel a b) (h2 : G.rfRel b c) (h3 : G.po c a) : False := by
  have hc' : Maz.Acyclic G.scStep := hc
  exact hc' a (Relation.TransGen.tail (Relation.TransGen.tail
    (Relation.TransGen.single (Or.inr (Or.inr (Or.inr h1)))) (Or.inr (Or.inl h2))) (Or.inl h3))

namespace RW

open Mono

/-- The source index of a read: `0` for `init` (and for no source), `j + 1` for
the write of index `j`. -/
def srcIdx : Option Ev → ℕ
  | some (.th e) => e.idx + 1
  | _ => 0

/-- `f_G(i+1)` of ex:rw-fix (reads numbered from `0`). -/
def fsrc (G : Graph) (i : ℕ) : ℕ := srcIdx (G.rf ⟨1, i, .read 0⟩)

/-- `(f_G(1), …, f_G(n))` of ex:rw-fix, `n` the number of reads. -/
def fvec (G : Graph) : List ℕ := (List.range (G.cnt 1)).map (fsrc G)

/-! ### ex:states -/

/-- ex:states: every thread of `P^rw` has a single local state. -/
theorem rw_single_state (t : Tid) : Subsingleton (St (rw.step t)) :=
  ⟨fun s s' => Quotient.inductionOn₂ s s' (fun _ _ => St.mk_eq_mk.mpr (fun _ => rfl))⟩

/-- ex:states: exactly one local state. -/
theorem rw_card_state (t : Tid) : Nat.card (St (rw.step t)) = 1 := by
  have := rw_single_state t
  exact Nat.card_of_subsingleton (St.mk _ [])

/-- The sequential program `p(u) = W(x, |u|)` of ex:states. -/
def lenProg : SeqProg := fun u => some (.write 0 u.length)

/-- ex:states: `u ≈_p u'` iff `|u| = |u'|`. -/
theorem lenProg_futEq_iff {u u' : List (Option Val)} :
    FutEq lenProg u u' ↔ u.length = u'.length := by
  constructor
  · intro h
    have := h []
    simpa [lenProg] using this
  · intro h x
    simp [lenProg, h]

/-- ex:states: `p` is not finite-state. -/
theorem lenProg_infinite : Infinite (St lenProg) := by
  refine Infinite.of_injective (fun k : ℕ => St.mk lenProg (List.replicate k none)) ?_
  intro k k' h
  simpa using lenProg_futEq_iff.mp (St.mk_eq_mk.mp h)

/-! ### ex:rw-terms -/

/-- ex:rw-terms: all terms over the threads of `P^rw` are valid. -/
theorem rw_valid (τ : List Tid) (h : ∀ t ∈ τ, t ∈ rw.threads) : Valid rw τ := by
  induction τ with
  | nil => exact fun h' => by cases h'
  | cons t τ ih =>
    have ht : t ∈ rw.threads := h t (by simp)
    obtain ⟨G, hG⟩ := Option.ne_none_iff_exists'.mp
      (ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    obtain ⟨a, ha⟩ : ∃ a, rw.step t (G.trace t) = some a := by
      have : t = 0 ∨ t = 1 := by simpa [rw] using ht
      rcases this with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨G', hs, -⟩ := exists_mstep (valt_execSC hG) ht ha
    unfold Valid
    rw [valt_cons_eq_some.mpr ⟨G, hG, hs⟩]
    exact Option.some_ne_none _

/-- ex:rw-terms: the six terms with two `W` (`0`) and two `R` (`1`), in the
order `RRWW, RWRW, RWWR, WRRW, WRWR, WWRR` of the paper (each list is the
string reversed), and their vectors `(f(1), f(2))`. -/
theorem rw_terms_table :
    ([[0,0,1,1], [0,1,0,1], [1,0,0,1], [0,1,1,0], [1,0,1,0], [1,1,0,0]] : List (List Tid)).map
        (fun τ => (valt rw τ).map fvec) =
      [some [0,0], some [0,1], some [0,2], some [1,1], some [1,2], some [2,2]] := by
  have h : (fun τ => (valt rw τ).map fvec) = fun τ => (valtCfg rw τ).map (fun c => fvec c.abs) := by
    funext τ
    rw [valt_eq_valtCfg, Option.map_map]
    rfl
  rw [h]
  decide +kernel

/-- `P^rw` with a second reader thread `2` (ex:rw-terms). -/
def rw3 : Program where
  threads := [0, 1, 2]
  threads_nodup := by decide
  step := fun t _ => match t with
    | 0 => some (.write 0 1)
    | 1 => some (.read 0)
    | 2 => some (.read 0)
    | _ => none
  mem := fun _ => 0
  step_none := by
    intro t ht
    match t with
    | 0 | 1 | 2 => simp at ht
    | _ + 3 => rfl

/-- ex:rw-terms: `valt` is not injective: `R₂R₃` and `R₃R₂` denote the same
graph. -/
theorem rw3_not_injective : valt rw3 [1, 2] = valt rw3 [2, 1] ∧ valt rw3 [1, 2] ≠ none := by
  have h1 : valtCfg rw3 [1, 2] = some ⟨rw3.mem, [⟨1, 0, .read 0⟩, ⟨2, 0, .read 0⟩],
      Function.update (Function.update (fun _ => none) ⟨2, 0, .read 0⟩ (some .init))
        ⟨1, 0, .read 0⟩ (some .init), fun _ => []⟩ := rfl
  have h2 : valtCfg rw3 [2, 1] = some ⟨rw3.mem, [⟨2, 0, .read 0⟩, ⟨1, 0, .read 0⟩],
      Function.update (Function.update (fun _ => none) ⟨1, 0, .read 0⟩ (some .init))
        ⟨2, 0, .read 0⟩ (some .init), fun _ => []⟩ := rfl
  rw [valt_eq_valtCfg, valt_eq_valtCfg, h1, h2]
  refine ⟨?_, by simp⟩
  change some (Config.abs _) = some (Config.abs _)
  congr 1
  apply Graph.ext
  · rfl
  · change List.toFinset _ = List.toFinset _
    decide
  · exact Function.update_comm (by decide) _ _ _
  · rfl

/-! ### ex:rw-fix, the case `n = m = 2` -/

/-- The events of an execution of `P^rw` belong to threads `0` and `1`. -/
theorem rw_events_card {G : Graph} (hG : ExecSC rw G) : G.events.card = G.cnt 0 + G.cnt 1 := by
  unfold Graph.cnt
  rw [← Finset.card_filter_add_card_filter_not (s := G.events) (p := fun e : TEv => e.tid = 0)]
  congr 1
  refine congrArg Finset.card (Finset.filter_congr (fun e he => ?_))
  rcases act_of_exec (fun _ _ => rfl) hG.2.1 he with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- ex:rw-fix, `n = m = 2`, by evaluation in the kernel: the configurations
reached by four maximal steps with two events of each thread have exactly the
six vectors of the text (one configuration per vector). -/
theorem rw_six_check :
    (((layerC rw 4).filter (fun c => c.cnt 1 == 2 && c.cnt 0 == 2)).map (fun c => fvec c.abs)).Perm
      [[0,0], [0,1], [0,2], [1,1], [1,2], [2,2]] := by
  decide +kernel

/-- ex:rw-fix, `n = m = 2`: the vectors `(f_G(1), f_G(2))` of the reachable
graphs with two reads and two writes are the six of the text. -/
theorem rw_six :
    fvec '' {G | GReach rw SC G ∧ G.cnt 1 = 2 ∧ G.cnt 0 = 2} =
      {[0,0], [0,1], [0,2], [1,1], [1,2], [2,2]} := by
  have key : ∀ l, l ∈ ((layerC rw 4).filter (fun c => c.cnt 1 == 2 && c.cnt 0 == 2)).map
      (fun c => fvec c.abs) ↔ l ∈ fvec '' {G | GReach rw SC G ∧ G.cnt 1 = 2 ∧ G.cnt 0 = 2} := by
    intro l
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, ⟨hc, h1, h0⟩, rfl⟩
      obtain ⟨hW, hE, -⟩ := layerC_inv rw 4 c hc
      exact ⟨c.abs, ⟨greach_sc_iff.mpr hE, by rw [← Config.cnt_eq c hW, h1],
        by rw [← Config.cnt_eq c hW, h0]⟩, rfl⟩
    · rintro ⟨G, ⟨hr, h1, h0⟩, rfl⟩
      have hsz : G.size = 4 + 1 := by
        unfold Graph.size
        rw [rw_events_card (greach_sc_iff.mp hr), h1, h0]
      obtain ⟨c, hc, rfl⟩ := (mem_layerC_abs rw 4 G).mpr ⟨hr, hsz⟩
      obtain ⟨hW, -, -⟩ := layerC_inv rw 4 c hc
      exact ⟨c, ⟨hc, by rw [Config.cnt_eq c hW, h1], by rw [Config.cnt_eq c hW, h0]⟩, rfl⟩
  ext l
  rw [← key, rw_six_check.mem_iff]
  simp

/-! ### ex:rw-cert -/

/-- `Bad^rw` (ex:rw-cert): two reads `r, r'` of thread `1` (the paper's thread
`2`) with `idx r < idx r'` whose sources are in the coherence order
`(rf r', rf r)`: a later read sees an older write. -/
def BadRW : Set Graph :=
  {G | ∃ r ∈ G.events, ∃ r' ∈ G.events, r.tid = 1 ∧ r'.tid = 1 ∧ r.IsRead ∧ r'.IsRead ∧
    r.idx < r'.idx ∧ ∃ w w', G.rf r = some w ∧ G.rf r' = some w' ∧ G.coRel w' w}

/-- In an execution of `P^rw` only the location `0` has thread writes. -/
theorem co_loc_eq_zero {G : Graph} (hG : ExecSC rw G) {x : Loc} {e : TEv} (he : e ∈ G.co x) :
    x = 0 := by
  obtain ⟨hev, v, hv⟩ := (hG.1.co_mem x e).mp he
  rcases act_of_exec (fun _ _ => rfl) hG.2.1 hev with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h] at hv
    exact (Act.write.inj hv).1.symm
  · rw [h] at hv
    cases hv

/-- No graph of `Exec_SC(P^rw)` is in `Bad^rw`: a bad pair of reads gives the
3-cycle `fr;rf;po` (the argument of the Claim of ex:rw-fix, direction ⇒). -/
theorem execSC_not_badRW {G : Graph} (hG : ExecSC rw G) : G ∉ BadRW := by
  rintro ⟨r, hr, r', hr', ht, ht', -, -, hlt, w, w', hw, hw', hco⟩
  have hact' : r'.act = .read 0 := by
    rcases act_of_exec (fun _ _ => rfl) hG.2.1 hr' with ⟨h, -⟩ | ⟨-, h⟩
    · rw [ht'] at h
      cases h
    · exact h
  cases w with
  | init => cases w' <;> exact (hco : False).elim
  | th e' =>
    have hfr : G.frRel (.th r') (.th e') := by
      cases w' with
      | init =>
        obtain ⟨x, hx⟩ := hco
        obtain rfl := co_loc_eq_zero hG hx
        exact ⟨r', e', 0, rfl, rfl, hr', hact', hx, Or.inl hw'⟩
      | th p =>
        obtain ⟨x, hx⟩ := hco
        obtain rfl := co_loc_eq_zero hG hx.2.1
        exact ⟨r', e', 0, rfl, rfl, hr', hact', hx.2.1, Or.inr ⟨p, hw', hx⟩⟩
    exact sc_cycle3 hG.2.2 hfr ⟨r, rfl, hr, hw⟩ ⟨hr, hr', ht.trans ht'.symm, hlt⟩

/-- The certificate `C = ({q}, q, δ ≡ q, γ(q) = Exec_SC(P^rw) \ Bad^rw)` of
ex:rw-cert.

The paper checks (C2) action by action. `a = W`: the step adds no read and
changes no `rf` edge, and it adds only `co` pairs ending in the new write,
which no read reads from; so `G' ∉ Bad^rw`. `a = R`: the new read `r'` has
`G'.rf(r') = comax_x(G)`, which is `co`-maximal, so
`(G'.rf(r'), G'.rf(r)) ∉ G'.co` for every earlier read `r`; pairs of earlier
reads are unchanged. Here (C2) is proved through global SC safety instead: the
successor of a maximal step is in `Exec_SC(P^rw)` (`MStep.execSC_right`), and
no graph of `Exec_SC(P^rw)` is in `Bad^rw` (`execSC_not_badRW`). -/
noncomputable def certRW : Certificate rw Unit where
  q₀ := ()
  δ := fun _ _ => some ()
  γ := fun _ => {G | ExecSC rw G ∧ G ∉ BadRW}
  init := ⟨execSC_init rw, execSC_not_badRW (execSC_init rw)⟩
  cons := by
    rintro - t G - G' hs
    have hE := (apT_eq_some_iff.mp hs).execSC_right
    exact ⟨(), rfl, hE, execSC_not_badRW hE⟩

/-- ex:rw-cert: (C3), `C` is a certificate of safety for `Bad^rw`. -/
theorem certRW_safety : certRW.IsSafetyFor BadRW :=
  fun _ => Set.disjoint_left.mpr fun _ hG hb => hG.2 hb

/-- ex:rw-cert: `P^rw` is safe for `Bad^rw`, by thm:soundness. -/
theorem rw_safe_badRW : Safe rw SC BadRW := certRW.safe certRW_safety

/-- ex:rw-cert: `γ(q) = Reach_SC(P^rw)`, the exact certificate. -/
theorem certRW_exact : certRW.γ () = {G | GReach rw SC G} := by
  ext G
  exact ⟨fun h => greach_sc_iff.mpr h.1,
    fun h => ⟨greach_sc_iff.mp h, execSC_not_badRW (greach_sc_iff.mp h)⟩⟩

/-- `γ'(q)` of ex:rw-cert: every read reads from `init`. -/
def gammaInit : Set Graph := {G | ∀ r ∈ G.events, ∀ x, r.act = .read x → G.rf r = some .init}

/-- `γ'(q)` with the read events tested by `IsRead` (a decidable form). -/
theorem mem_gammaInit_iff {G : Graph} :
    G ∈ gammaInit ↔ ∀ r ∈ G.events, r.act.IsRead → G.rf r = some .init := by
  constructor
  · intro h r hr hrd
    cases hact : r.act with
    | read x => exact h r hr x hact
    | write x v =>
      rw [hact] at hrd
      exact hrd.elim
  · intro h r hr x hx
    exact h r hr (by rw [hx]; trivial)

/-- ex:rw-cert: (C2) fails for `γ'` at `a = R` and `G = valt(W) ∈ γ'(q)`, since
`valt(WR) ∉ γ'(q)`. -/
theorem rw_cert_wrong :
    ∃ G G', valt rw [0] = some G ∧ G ∈ gammaInit ∧ apT rw 1 G = some G' ∧ G' ∉ gammaInit := by
  obtain ⟨G, hG, hGi⟩ := exists_valt_of_valtCfg (P := rw) (τ := [0])
    (p := fun G => ∀ r ∈ G.events, r.act.IsRead → G.rf r = some .init) (by decide +kernel)
  obtain ⟨G', hG', hG'i⟩ := exists_valt_of_valtCfg (P := rw) (τ := [1, 0])
    (p := fun G => ¬ ∀ r ∈ G.events, r.act.IsRead → G.rf r = some .init) (by decide +kernel)
  obtain ⟨G₀, h₀, hs⟩ := valt_cons_eq_some.mp hG'
  rw [hG] at h₀
  obtain rfl := Option.some.inj h₀
  exact ⟨G, G', hG, mem_gammaInit_iff.mpr hGi, apT_eq_some_iff.mpr hs,
    fun h => hG'i (mem_gammaInit_iff.mp h)⟩

/-- ex:rw-cert, stronger than the text: no one-state certificate (carrier
`Unit`, any `δ`) has the concretization `γ'`. -/
theorem rw_no_cert_init : ¬ ∃ C : Certificate rw Unit, ∀ q, C.γ q = gammaInit := by
  rintro ⟨C, hC⟩
  obtain ⟨G, G', -, hG, hs, hG'⟩ := rw_cert_wrong
  obtain ⟨q', -, hq'⟩ := C.cons () 1 G (by rw [hC]; exact hG) G' hs
  rw [hC] at hq'
  exact hG' hq'

/-! ### ex:rw-history and rem:forgets, the concrete part -/

/-- `Bad^old` (ex:rw-history): some read reads from `init`. -/
def BadOld : Set Graph := {G | ∃ r ∈ G.events, r.IsRead ∧ G.rf r = some .init}

/-- ex:rw-history: `valt(RW)` and `valt(WR)` have the same configuration, the
first is in `Bad^old`, the second not. -/
theorem rw_history :
    ∃ G₁ G₂, valt rw [0, 1] = some G₁ ∧ valt rw [1, 0] = some G₂ ∧
      conf rw G₁ = conf rw G₂ ∧ G₁ ∈ BadOld ∧ G₂ ∉ BadOld := by
  obtain ⟨G₁, h₁, hm₁, hb₁⟩ := exists_valt_of_valtCfg (P := rw) (τ := [0, 1])
    (p := fun G => G.memOf 0 = 1 ∧ ∃ r ∈ G.events, r.IsRead ∧ G.rf r = some .init)
    (by decide +kernel)
  obtain ⟨G₂, h₂, hm₂, hb₂⟩ := exists_valt_of_valtCfg (P := rw) (τ := [1, 0])
    (p := fun G => G.memOf 0 = 1 ∧ ¬ ∃ r ∈ G.events, r.IsRead ∧ G.rf r = some .init)
    (by decide +kernel)
  have hE₁ := valt_execSC h₁
  have hE₂ := valt_execSC h₂
  refine ⟨G₁, G₂, h₁, h₂, conf_eq_iff.mpr ⟨fun _ _ => rfl, funext fun x => ?_⟩, hb₁, hb₂⟩
  by_cases hx : x = 0
  · subst hx
    rw [hm₁, hm₂]
  · rw [memOf_of_ne (fun _ _ => rfl) hE₁.1 hE₁.2.1 hx,
      memOf_of_ne (fun _ _ => rfl) hE₂.1 hE₂.2.1 hx, hE₁.2.1.1, hE₂.2.1.1]

/-- ex:rw-history, rem:forgets: `Bad^old` is not a union of classes of the
kernel of `h`; it cannot be checked on configurations. -/
theorem badOld_not_confDetermined : ¬ ConfDetermined rw BadOld := by
  rw [confDetermined_iff]
  intro h
  obtain ⟨G₁, G₂, h₁, h₂, hc, hb₁, hb₂⟩ := rw_history
  exact hb₂ ((h G₁ G₂ (valt_range.mp ⟨_, h₁⟩) (valt_range.mp ⟨_, h₂⟩) hc).mp hb₁)

/-- `P^rw` has a reachable graph with `k` thread events, for every `k`. -/
theorem rw_greach_card (k : ℕ) : ∃ G, GReach rw SC G ∧ G.events.card = k := by
  induction k with
  | zero => exact ⟨Graph.init rw.mem, Relation.ReflTransGen.refl, rfl⟩
  | succ k ih =>
    obtain ⟨G, hG, hk⟩ := ih
    obtain ⟨G', hs, -⟩ :=
      exists_mstep (greach_sc_iff.mp hG) (t := 0) (by simp [rw]) (a := .write 0 1) rfl
    refine ⟨G', hG.tail hs.gstep, ?_⟩
    have := hs.gstep.size
    unfold Graph.size at this
    omega

/-- rem:forgets (a): `P^rw` has infinitely many reachable graphs. -/
theorem rw_greach_infinite : {G | GReach rw SC G}.Infinite := by
  intro hfin
  have himg : (Set.univ : Set ℕ) ⊆ (fun G : Graph => G.events.card) '' {G | GReach rw SC G} := by
    intro k _
    obtain ⟨G, hG, hk⟩ := rw_greach_card k
    exact ⟨G, hG, hk⟩
  exact Set.infinite_univ ((hfin.image _).subset himg)

/-- rem:forgets (a): the reachable configurations of `P^rw` are the two with
the initial local states and `μ(x) ∈ {0, 1}`. -/
theorem rw_opReach_eq :
    {c | OpReach rw c} =
      {c | c.1 = (conf₀ rw).1 ∧ (c.2 = rw.mem ∨ c.2 = Function.update rw.mem 0 1)} := by
  have hst : ∀ s s' : (t : Tid) → St (rw.step t), s = s' :=
    fun s s' => funext fun t => (rw_single_state t).elim _ _
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨rfl, Or.inl rfl⟩
    | @tail c₁ c₂ _ hs ih =>
      obtain ⟨t, a, hact, hc'⟩ := hs
      obtain ⟨h1, h2⟩ := ih
      refine ⟨hst _ _, ?_⟩
      have hstep : rw.step t [] = some a := by
        rw [h1] at hact
        exact hact
      cases a with
      | write x v =>
        have hc'' : c₂ = (Function.update c₁.1 t ((c₁.1 t).app none), Function.update c₁.2 x v) :=
          hc'
        have hxv : x = 0 ∧ v = 1 := by
          rcases t with _ | _ | t
          · simp only [rw, Option.some.injEq, Act.write.injEq] at hstep
            obtain ⟨h1, h2⟩ := hstep
            subst h1 h2
            exact ⟨rfl, rfl⟩
          · simp [rw] at hstep
          · simp [rw] at hstep
        obtain ⟨rfl, rfl⟩ := hxv
        subst hc''
        right
        rcases h2 with h2 | h2
        · change Function.update c₁.2 0 1 = _
          rw [h2]
        · change Function.update c₁.2 0 1 = _
          rw [h2, Function.update_idem]
      | read x =>
        have hc'' : c₂ = (Function.update c₁.1 t ((c₁.1 t).app (some (c₁.2 x))), c₁.2) := hc'
        subst hc''
        exact h2
  · rintro ⟨h1, h2 | h2⟩
    · have : c = conf₀ rw := Prod.ext h1 h2
      subst this
      exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨0, .write 0 1, rfl, ?_⟩
      exact Prod.ext (hst _ _) h2

/-- rem:forgets (a): `h` maps the reachable graphs of `P^rw` onto two
configurations. -/
theorem rw_opReach_ncard : {c | OpReach rw c}.ncard = 2 := by
  rw [rw_opReach_eq]
  have : {c : Conf rw | c.1 = (conf₀ rw).1 ∧ (c.2 = rw.mem ∨ c.2 = Function.update rw.mem 0 1)} =
      {((conf₀ rw).1, rw.mem), ((conf₀ rw).1, Function.update rw.mem 0 1)} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
    tauto
  rw [this, Set.ncard_pair]
  intro h
  have := congrFun (congrArg Prod.snd h) 0
  simp [rw] at this

end RW

end Trust
