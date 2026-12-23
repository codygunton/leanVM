module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.S2
public import ProverAsm.Bus.X64.Sort.SmallP.Mid

/-!
# `quicksort<Range<usize>>`'s small sort: the inlined `sort4_stable`s

From `8` elements, below `16`, each half's first four are sorted by an inlined `sort4_stable` (`SmallP.grp`), as
`SsUU.Sort4`'s for ranges compared by their start. What the picks (`SsRng.Picks`) evaluate to: over a region at
element `o` of `cur`, `sort4_stable`'s choices `s4 (ltI keyR cur) o` (`ev_picks`), and the fifth comparison
(`ev_c5`). The steps: `to_s8` places `v[0, 4)`; `s8_step` the first group's picks (`q1`); `q1_step` its three below
its maximum to the scratch and the second group's picks (`q2`); `q2_step` the rest to the scratch, then the left
half's insertion from `4`, or for `h = 4` the right half's.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss ProverAsm.Bus.X64.Sort.QsK.SsF
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins ltI s4 s4_lt grp ev_step)
open ProverX64V3Clmul.Bus.Closure10Closure2Closure05

set_option Elab.async false

@[expose] public section

/-! ## The picks' values -/

section
variable [Kraken.Labels] {E : Env}

/-- `16` times a truncated byte. -/
theorem ev_iCz (c : SBool) :
    (Sym.bin .shl .W32 (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0)))) (.lit 4)).eval E =
      if c.eval E then BitVec.ofNat 64 16 else BitVec.ofNat 64 0 := by
  show BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 4) = _
  cases c.eval E <;> decide

/-- `16` times a byte xor `3`. -/
theorem ev_iDz (c : SBool) :
    (Sym.bin .shl .W32 (.bin .xor .W32 (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))) (.lit 3)) (.lit 4)).eval E =
      if c.eval E then BitVec.ofNat 64 32 else BitVec.ofNat 64 48 := by
  show BinOp.apply .shl .W32 (BinOp.apply .xor .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 4) = _
  cases c.eval E <;> decide

/-- The compare of the ranges at two regions' bases: the fifth comparison. -/
theorem ev_c5 {ur ul n n' : Nat} {a b : BitVec 64} {x y : T} (hur : E.regions[ur]? = some (a, n))
    (hul : E.regions[ul]? = some (b, n')) (hx : PairAt E.mem0 a x) (hy : PairAt E.mem0 b y) :
    (c5 ur ul).eval E = SmallP.ltB keyR x y := by
  obtain ⟨x0, -⟩ := pair_load hur (o := 0) (by rw [BitVec.add_zero]; exact hx)
  obtain ⟨y0, -⟩ := pair_load hul (o := 0) (by rw [BitVec.add_zero]; exact hy)
  exact ev_ltN x0 y0 (pair_lt hx).1 (pair_lt hy).1

end

section
variable [Kraken.Labels] {E : Env} {cur : List T} {v : BitVec 64} {r o nr : Nat}
  (hb : E.regions[r]? = some (el v o, nr)) (hv : ElemsAt PairAt 16 E.mem0 v cur) (ho : o + 4 ≤ cur.length)
include hb hv ho

/-- `is_less` on `cur`'s indices. -/
local notation "lt" => ltI keyR cur

/-- The compare of elements `o + j1` and `o + j2` of the group. -/
theorem ev_cmp {j1 j2 : Nat} (h1 : j1 < 4) (h2 : j2 < 4) :
    (SBool.cmp .ult .W64 (.load r (16 * j1) 8) (.load r (16 * j2) 8)).eval E = lt (o + j1) (o + j2) :=
  ev_ltN (wd hb hv ho h1).1 (wd hb hv ho h2).1 (wd_lt hv ho (by omega)).1 (wd_lt hv ho (by omega)).1

theorem ev_c1 : (c1 r).eval E = lt (o + 1) o := ev_cmp hb hv ho (j1 := 1) (j2 := 0) (by omega) (by omega)

theorem ev_c2 : (c2 r).eval E = lt (o + 3) (o + 2) := ev_cmp hb hv ho (j1 := 3) (j2 := 2) (by omega) (by omega)

theorem ev_iA : (iA r).eval E = BitVec.ofNat 64 (16 * (nA keyR cur o - o)) := by
  rw [iA, b16, ev_step, ev_c1 hb hv ho]; unfold nA; split <;> simp

theorem ev_iB : (iB r).eval E = BitVec.ofNat 64 (16 * (nB keyR cur o - o)) := by
  rw [iB, b16, ev_step, ev_not, ev_c1 hb hv ho]; unfold nB; split <;> simp_all

theorem ev_iC : (iC r).eval E = BitVec.ofNat 64 (16 * (nC keyR cur o - o - 2)) := by
  rw [iC, ev_iCz, ev_c2 hb hv ho]; unfold nC; split <;> simp

theorem ev_iD : (iD r).eval E = BitVec.ofNat 64 (16 * (nD keyR cur o - o)) := by
  rw [iD, ev_iDz, ev_c2 hb hv ho]; unfold nD; split <;> simp

theorem ev_c3 : (c3 r).eval E = lt (nC keyR cur o) (nA keyR cur o) := by
  obtain ⟨a1, a2⟩ := nA_le (key := keyR) (cur := cur) (o := o)
  obtain ⟨c1', c2'⟩ := nC_le (key := keyR) (cur := cur) (o := o)
  have kc := wdx hb hv ho (i := nC keyR cur o) (c := 32) (ix := iC r) (by omega) (by omega)
    (by rw [ev_iC hb hv ho, toNat16 (by omega)]; omega)
  have ka := wdx hb hv ho (i := nA keyR cur o) (c := 0) (ix := iA r) (by omega) (by omega)
    (by rw [ev_iA hb hv ho, toNat16 (by omega)]; omega)
  exact ev_ltN kc.1 ka.1 (wd_lt hv ho c2').1 (wd_lt hv ho a2).1

theorem ev_c4 : (c4 r).eval E = lt (nD keyR cur o) (nB keyR cur o) := by
  obtain ⟨b1, b2⟩ := nB_le (key := keyR) (cur := cur) (o := o)
  obtain ⟨d1, d2⟩ := nD_le (key := keyR) (cur := cur) (o := o)
  have kd := wdx hb hv ho (i := nD keyR cur o) (c := 0) (ix := iD r) (by omega) (by omega)
    (by rw [ev_iD hb hv ho, toNat16 (by omega)]; omega)
  have kb := wdx hb hv ho (i := nB keyR cur o) (c := 0) (ix := iB r) (by omega) (by omega)
    (by rw [ev_iB hb hv ho, toNat16 (by omega)]; omega)
  exact ev_ltN kd.1 kb.1 (wd_lt hv ho d2).1 (wd_lt hv ho b2).1

/-- **The picks** are `s4`'s, from the addresses of `a` to `d`. -/
theorem ev_picks {pa pb pc pd : Sym} (ha : pa.eval E = el v (nA keyR cur o))
    (hb' : pb.eval E = el v (nB keyR cur o)) (hc : pc.eval E = el v (nC keyR cur o))
    (hd : pd.eval E = el v (nD keyR cur o)) :
    (minU r pa pc).eval E = el v (s4 lt o).1 ∧ (ulU r pa pb pc).eval E = el v (s4 lt o).2.1 ∧
      (urU r pb pc pd).eval E = el v (s4 lt o).2.2.1 ∧ (maxU r pb pd).eval E = el v (s4 lt o).2.2.2 := by
  have e3 := ev_c3 hb hv ho
  have e4 := ev_c4 hb hv ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [minU, ev_ite, e3, ha, hc, s4_1]
    exact (apply_ite (el v) _ _ _).symm
  · rw [ulU, ev_ite, ev_ite, e3, e4, ha, hb', hc, s4_2, ← apply_ite (el v), ← apply_ite (el v)]
  · rw [urU, ev_ite, ev_ite, e3, e4, hb', hc, hd, s4_3, ← apply_ite (el v), ← apply_ite (el v)]
  · rw [maxU, ev_ite, ev_not, e4, hb', hd, s4_4, ite_notB]
    exact (apply_ite (el v) _ _ _).symm

end

/-- The addresses of a group's `a` to `d`, from its first element's `w`. -/
theorem ev_pAddr [Kraken.Labels] {E : Env} {v : BitVec 64} {o : Nat} {x ix : Sym}
    (hx : x.eval E = el v o) {kk : Nat} (hk : o ≤ kk) (hix : ix.eval E = BitVec.ofNat 64 (16 * (kk - o))) :
    (Sym.bin .add .W64 x ix).eval E = el v kk := by
  rw [ev_add, hx, hix, el_off _ hk]

/-- `c`'s address, `32` past its index's. -/
theorem ev_pC [Kraken.Labels] {E : Env} {v : BitVec 64} {o kk : Nat} {s : Sym} (h2 : o + 2 ≤ kk)
    (hs : s.eval E = el v o + BitVec.ofNat 64 (16 * (kk - o - 2))) :
    (Sym.bin .add .W64 (.lit 32) s).eval E = el v kk := by
  rw [ev_add, ev_lit, hs, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * (kk - o - 2) + 32 = 16 * (kk - o) by omega, el_off _ (by omega)]

/-! ## The steps -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **From `8` elements, into `s8`**: from the frame's top at `285`, `v[0, 4)` born. -/
theorem to_s8 (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 16 F' k S σ xs m0 top285 P g st) {pre cur : List T} (hAp : Parts D xs m0 pre top285 g)
    {σc : RtState} (hlen : pre.length + cur.length = xs.length) (h8 : 8 ≤ cur.length) (h16 : cur.length < 16)
    (e20 : g 20 = vC m0 pre) (e21 : g 21 = BitVec.ofNat 64 cur.length) (e31 : g 31 = BitVec.ofNat 64 (hl cur))
    (hB : Base LeR rt S σ xs m0 σc pre cur st.data) (hv : EAt st.data (vC m0 pre) cur) :
    AtQ 16 F' k S σ xs m0 s8 (fact rt S σ xs m0 0) (gOf (σOf s8 top285.S) (top285.envAt k g st.data)) st := by
  set E := top285.envAt k g st.data with hE
  set g' := gOf (σOf s8 top285.S) E with hg'
  have gv : ∀ j, j ∈ [20, 21, 31] → g' j = g j := fun j hj => by
    rw [hg', gOf_of gTS8 (j := j) (x := .var j) (by simp only [idG]; exact List.mem_map_of_mem hj)]; rfl
  have g20 : g' 20 = vC m0 pre := (gv 20 (by decide)).trans e20
  have g21 : g' 21 = BitVec.ofNat 64 cur.length := (gv 21 (by decide)).trans e21
  have g31 : g' 31 = BitVec.ofNat 64 (hl cur) := (gv 31 (by decide)).trans e31
  refine At.of (to_topL (D := D) (P' := PS8 rt S σ xs m0 σc pre cur) (locs := [(vL pre 0, 64)])
    hpre hS hA rfl rfl hAp hA.m hA.pc okTS8 rfl rfl (fun r h1 h2 => by simp [s8] at h2 ⊢; omega) ?_
    ⟨?_, ?_⟩ ?_ (fun q hq => by simp [s8, top285, top, shrinkC, frOnly] at hq)
    ⟨hB, ⟨g20, g21, by omega⟩, h8, h16, hv, g31⟩)
  · show [(g' 20, 64)] = _
    simp only [List.map_cons, List.map_nil, vL_addr, g20, el_zero]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hD : D = 848 := rfl
    rcases hp with rfl
    simp only [Loc.Ok]; omega
  · intro i j hi hj hij
    simp only [List.length_cons, List.length_nil] at hi hj
    omega
  · intro q hq
    simp only [s8, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show g' 20 = (s8.envAt k g' st.data).base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (s8.envAt k g' st.data).regions[1]? = some (g' 20, 64) from rfl)]
    exact (BitVec.add_zero _).symm

/-- **The first `sort4_stable`'s comparisons**: from `s8` to `q1`, its picks the ghosts `33` to `36`. -/
theorem s8_step (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 s8 (fact rt S σ xs m0 0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 0 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨hB, ⟨e20, e21, h33⟩, h8, h16, hv, e31⟩, hpA⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hh : hl cur = cur.length / 2 := rfl
  have hlen : pre.length + cur.length = xs.length := by simpa using hB.2.2.2.1.length_eq
  set E := s8.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (el (vC m0 pre) 0, 64) := by
    rw [reg_at, el_zero]; show some (g 20, 64) = _; rw [e20]
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := base_fr hA
  have v20 : (Sym.var 20).eval E = el (vC m0 pre) 0 := by rw [el_zero]; exact e20
  have v31 : (Sym.var 31).eval E = BitVec.ofNat 64 (hl cur) := e31
  have ho : 0 + 4 ≤ cur.length := by omega
  refine At2.walk hp hA (cuts := cutsS) (jt := rngJt) wS8 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hB', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm (ww_of_edgeOk2 okS8Q1) hB
  have hv' : EAt st'.data (vC m0 pre) cur :=
    ElemsAt.of_eq pairAt_local hv fun t _ => hm.sameOutside_within hA.wf wS8w _ fun ⟨q, hq, _⟩ => by cases hq
  -- the picks
  obtain ⟨a1, -⟩ := nA_le (key := keyR) (cur := cur) (o := 0)
  obtain ⟨b1, -⟩ := nB_le (key := keyR) (cur := cur) (o := 0)
  obtain ⟨c1', -⟩ := nC_le (key := keyR) (cur := cur) (o := 0)
  obtain ⟨d1, -⟩ := nD_le (key := keyR) (cur := cur) (o := 0)
  have adC : pC1.eval E = el (vC m0 pre) (nC keyR cur 0) :=
    ev_pC (o := 0) c1' (by rw [ev_add, v20, ev_iC r1 hv ho])
  obtain ⟨p1, p2, p3, p4⟩ := ev_picks r1 hv ho (ev_pAddr v20 a1 (ev_iA r1 hv ho))
    (ev_pAddr v20 b1 (ev_iB r1 hv ho)) adC (ev_pAddr v20 d1 (ev_iD r1 hv ho))
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltI keyR cur) 0
  -- the ghosts
  have gk := fun j x (hj : (j, x) ∈ idG [20, 21, 31] ++ [(33, minU 1 pA1 pC1), (34, ulU 1 pA1 pB1 pC1),
      (35, urU 1 pB1 pC1 pD1), (36, maxU 1 pB1 pD1), (25, vHs), (26, .ptr 0 (-776))]) => gOf_of gS8Q1 hj E
  have g20 := (gk 20 (.var 20) (by decide)).trans e20
  have g21 := (gk 21 (.var 21) (by decide)).trans e21
  have g31 := (gk 31 (.var 31) (by decide)).trans e31
  have g33 := (gk 33 _ (by decide)).trans p1
  have g34 := (gk 34 _ (by decide)).trans p2
  have g35 := (gk 35 _ (by decide)).trans p3
  have g36 := (gk 36 _ (by decide)).trans p4
  have g25 : gOf (σOf q1 wS8.S0) E 25 = el (vC m0 pre) (hl cur) :=
    (gk 25 vHs (by decide)).trans (by rw [vHs, ev_add, ev_sh4 v31 (by omega)]; show g 20 + _ = _; rw [e20])
  have g26 : gOf (σOf q1 wS8.S0) E 26 = sp m0 :=
    (gk 26 (.ptr 0 (-776)) (by decide)).trans (by rw [ev_ptr r0, e17, sp_eq])
  set g' := gOf (σOf q1 wS8.S0) E with hg'
  have e17' : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := (e17_of okS8Q1).trans e17
  set E2 := q1.envAt k g' st'.data with hE2
  have h02 : E2.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [reg_at]; show some (g' 17, 56) = _; rw [e17']
  have bq : ∀ r (p : Nat × Nat), q1.rs[r]? = some p → E2.base r = g' p.1 := fun r p h =>
    Env.base_eq (by rw [reg_at, h]; rfl)
  have hl4 : 4 ≤ hl cur := by omega
  refine .done _ (Next.to 1 (At.of (to_topL (D := D) (P' := PQ1 rt S σ xs m0 σc pre cur)
    (locs := [(vL pre (hl cur), 64), (spL 0, 64), (vL pre (s4 (ltI keyR cur) 0).1, 16),
      (vL pre (s4 (ltI keyR cur) 0).2.1, 16), (vL pre (s4 (ltI keyR cur) 0).2.2.1, 16),
      (vL pre (s4 (ltI keyR cur) 0).2.2.2, 16)])
    hpre hS hA rfl rfl hpA hm hpc okS8Q1 rfl rfl
    (fun r h1 h2 => by have : (node 1).rs.length = 7 := rfl; simp only [node, q1, List.mem_cons]; omega) ?_ ⟨?_, ?_⟩ ?_ ?_
    ⟨⟨hB', ⟨g20, g21, h33⟩, h8, h16, hv', g31⟩, g33, g34, g35, g36⟩)) (μ_rank (by decide) _ _ _ _))
  · show [(g' 25, 64), (g' 26, 64), (g' 33, 16), (g' 34, 16), (g' 35, 16), (g' 36, 16)] = _
    simp only [List.map_cons, List.map_nil, vL_addr, spL_addr, g25, g26, g33, g34, g35, g36, BitVec.add_zero]
  · intro p hp
    have hD : D = 848 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Loc.Ok] <;> omega
  · intro i j hi hj hij hro
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [Loc.Disj, node, q1] at hro ⊢
  · intro q hq
    simp only [node, q1, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · rw [List.mem_singleton] at hq
      subst hq
      show (Sym.bin .add .W64 (.var 20) (sh4 (.var 31))).eval E2 = E2.base 1 + BitVec.ofInt 64 0
      rw [bq 1 (25, 64) rfl, g25, ev_add, ofInt0, ev_sh4 (show (Sym.var 31).eval E2 = _ from g31) (by omega)]
      exact congrArg (· + _) g20
    · unfold scrA at hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      obtain ⟨n, hn, rfl⟩ : ∃ n : Nat, n < 8 ∧ j = (n : Int) := by simpa using hj
      exact (ev_spW hn h02).trans (congrArg (· + _) ((bq 2 (26, 64) rfl).trans g26).symm)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (bq 3 (33, 16) rfl).symm.trans (ofInt0 _).symm
      · exact (bq 4 (34, 16) rfl).symm.trans (ofInt0 _).symm
      · exact (bq 5 (35, 16) rfl).symm.trans (ofInt0 _).symm
      · exact (bq 6 (36, 16) rfl).symm.trans (ofInt0 _).symm
  · intro q hq
    simp only [node, q1, List.mem_singleton] at hq
    subst hq
    refine alignR (show E2.regions[2]? = some (g' 26, 64) from rfl) ?_
    rw [g26]; exact sp_align16 hpre hS

/-- **The first `sort4_stable`'s stores, the second's comparisons**: from `q1` to `q2`, the first group's three below
its maximum in the scratch, the second group's picks the ghosts `37` to `40`. -/
theorem q1_step (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 q1 (fact rt S σ xs m0 1) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 1 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨⟨hB, ⟨e20, e21, h33⟩, h8, h16, hv, e31⟩, e33, e34, e35, e36⟩, hpA⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hh : hl cur = cur.length / 2 := rfl
  have hlen : pre.length + cur.length = xs.length := by simpa using hB.2.2.2.1.length_eq
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltI keyR cur) 0
  set E := q1.envAt k g st.data with hE
  have rg : ∀ r j, q1.rs[r]? = some (j, 16) → E.regions[r]? = some (g j, 16) := fun r j h => by rw [reg_at, h]; rfl
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := base_fr hA
  -- the regions' bases, by the cut's aliases
  have al : ∀ x r o, q1.S.aliases.lookup x = some (r, o) → x.eval E = E.base r + BitVec.ofInt 64 o :=
    hA.m.aliases
  have v31 : (Sym.var 31).eval E = BitVec.ofNat 64 (hl cur) := e31
  have vH : vHs.eval E = el (vC m0 pre) (hl cur) := by
    rw [vHs, ev_add, ev_sh4 v31 (by omega)]; show g 20 + _ = _; rw [e20]
  have g25 : g 25 = el (vC m0 pre) (hl cur) := by
    have := al vHs 1 0 (by decide)
    rw [Env.base_eq (show E.regions[1]? = some (g 25, 64) by rw [reg_at]; rfl), ofInt0, vH] at this
    exact this.symm
  have g26 : g 26 = sp m0 := by
    have := al (.ptr 0 (-776 + 8 * ((0 : Nat) : Int))) 2 (8 * ((0 : Nat) : Int)) (by decide)
    rw [Env.base_eq (show E.regions[2]? = some (g 26, 64) by rw [reg_at]; rfl), ev_spW (by decide) (by
      rw [r0, e17])] at this
    simpa using this.symm
  have r1 : E.regions[1]? = some (el (vC m0 pre) (hl cur), 64) := by rw [reg_at, ← g25]; rfl
  have r2 : E.regions[2]? = some (sp m0, 64) := by rw [reg_at, ← g26]; rfl
  have r3 := rg 3 33 rfl
  have r4 := rg 4 34 rfl
  have r5 := rg 5 35 rfl
  rw [e33] at r3
  rw [e34] at r4
  rw [e35] at r5
  -- numbers
  have hV0 := el_v_nat hpre hB.2.2.2.1 (i := 0) (by omega)
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  rw [el_zero] at hV0 hR0
  replace hV0 : (vC m0 pre).toNat = _ := hV0
  have hpA' := hpA
  refine At2.walk hp hA (cuts := cutsS) (jt := rngJt) wQ1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hB', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm (ww_of_edgeOk2 okQ1Q2) hB
  have hso := hm.sameOutside_within hA.wf wQ1w
  have hv' : EAt st'.data (vC m0 pre) cur := keep_run hso hv (by omega) fun q hq b n hb => by
    rw [List.mem_singleton] at hq; subst hq
    rw [r2, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb
    dsimp only; omega
  -- the first group's three below its maximum
  have pr := fun i (hi : i < cur.length) => run_get hv hi
  obtain ⟨c0, c1', c2'⟩ := cQ1
  have hc5 : (c5 5 4).eval E = ltI keyR cur (s4 (ltI keyR cur) 0).2.2.1 (s4 (ltI keyR cur) 0).2.1 :=
    ev_c5 r5 r4 (pr _ (by omega)) (pr _ (by omega))
  have s0 := put_pair hm r2 c0 (by omega) r3 (o' := 0) (by rw [BitVec.add_zero]; exact pr _ (by omega))
  have s1 := put_sel hm r2 c1' (by omega) r5 r4 (pr _ (by omega)) (pr _ (by omega))
  have s2 := put_sel hm r2 c2' (by omega) r4 r5 (pr _ (by omega)) (pr _ (by omega))
  rw [hc5, ← apply_ite (cur.getD · default)] at s1 s2
  have hsc : EAt st'.data (sp m0) ((grp keyR cur 0).take 3) := by
    rw [SmallP.grp_s4]
    intro i hi
    simp only [List.take, List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ => exact s0
    | 1, _ => exact s1
    | 2, _ => exact s2
  -- the second group's picks
  have hh4 : hl cur + 4 ≤ cur.length := by omega
  obtain ⟨a1, -⟩ := nA_le (key := keyR) (cur := cur) (o := hl cur)
  obtain ⟨b1, -⟩ := nB_le (key := keyR) (cur := cur) (o := hl cur)
  obtain ⟨cc1, -⟩ := nC_le (key := keyR) (cur := cur) (o := hl cur)
  obtain ⟨d1, -⟩ := nD_le (key := keyR) (cur := cur) (o := hl cur)
  have adC : pC2.eval E = el (vC m0 pre) (nC keyR cur (hl cur)) :=
    ev_pC cc1 (by rw [ev_add, vH, ev_iC r1 hv hh4, BitVec.add_comm])
  obtain ⟨p1, p2, p3, p4⟩ := ev_picks r1 hv hh4 (ev_pAddr vH a1 (ev_iA r1 hv hh4))
    (ev_pAddr vH b1 (ev_iB r1 hv hh4)) adC (ev_pAddr vH d1 (ev_iD r1 hv hh4))
  obtain ⟨m1, m2, m3, m4⟩ := s4_lt (ltI keyR cur) (hl cur)
  -- the ghosts
  have gk := fun j x (hj : (j, x) ∈ idG [20, 21, 31, 36] ++ [(37, minU 1 pA2 pC2), (38, maxU 1 pB2 pD2),
      (39, urU 1 pB2 pC2 pD2), (40, ulU 1 pA2 pB2 pC2), (26, .ptr 0 (-776)),
      (27, addL (spAdd (sh4 (.var 31))) 32)]) => gOf_of gQ1Q2 hj E
  have g20 := (gk 20 (.var 20) (by decide)).trans e20
  have g21 := (gk 21 (.var 21) (by decide)).trans e21
  have g31 := (gk 31 (.var 31) (by decide)).trans e31
  have g36 := (gk 36 (.var 36) (by decide)).trans e36
  have g37 := (gk 37 _ (by decide)).trans p1
  have g38 := (gk 38 _ (by decide)).trans p4
  have g39 := (gk 39 _ (by decide)).trans p3
  have g40 := (gk 40 _ (by decide)).trans p2
  have g26' : gOf (σOf q2 wQ1.S0) E 26 = sp m0 :=
    (gk 26 (.ptr 0 (-776)) (by decide)).trans (by rw [ev_ptr r0, e17, sp_eq])
  have g27 : gOf (σOf q2 wQ1.S0) E 27 = el (sp m0) (hl cur) :=
    (gk 27 (addL (spAdd (sh4 (.var 31))) 32) (by decide)).trans (by
      rw [Ss.addL, ev_add, ev_spAdd r0, ev_sh4 v31 (by omega), ev_lit, e17, ← rs_el m0 (hl cur),
        show 16 * (hl cur + 2) = 16 * hl cur + 32 by omega, BitVec.ofNat_add, BitVec.add_assoc (_ + _)])
  set g' := gOf (σOf q2 wQ1.S0) E with hg'
  have e17' : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := (e17_of okQ1Q2).trans e17
  set E2 := q2.envAt k g' st'.data with hE2
  have h02 : E2.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [reg_at]; show some (g' 17, 56) = _; rw [e17']
  have bq : ∀ r (p : Nat × Nat), q2.rs[r]? = some p → E2.base r = g' p.1 := fun r p h =>
    Env.base_eq (by rw [reg_at, h]; rfl)
  have hl4 : 4 ≤ hl cur := by omega
  have hl8 : hl cur < 8 := by omega
  refine .done _ (Next.to 2 (At.of (to_topL (D := D) (P' := PQ2 rt S σ xs m0 σc pre cur)
    (locs := [(spL 0, 64), (spL (16 * hl cur), 64), (vL pre (s4 (ltI keyR cur) 0).2.2.2, 16),
      (vL pre (s4 (ltI keyR cur) (hl cur)).1, 16), (vL pre (s4 (ltI keyR cur) (hl cur)).2.2.2, 16),
      (vL pre (s4 (ltI keyR cur) (hl cur)).2.2.1, 16), (vL pre (s4 (ltI keyR cur) (hl cur)).2.1, 16)])
    hpre hS hA rfl rfl hpA hm hpc okQ1Q2 rfl rfl
    (fun r h1 h2 => by have : (node 2).rs.length = 8 := rfl; simp only [node, q2, List.mem_cons]; omega) ?_ ⟨?_, ?_⟩ ?_ ?_
    ⟨⟨hB', ⟨g20, g21, h33⟩, h8, h16, hv', g31⟩, hsc, g36, g37, g38, g39, g40⟩)) (μ_rank (by decide) _ _ _ _))
  · show [(g' 26, 64), (g' 27, 64), (g' 36, 16), (g' 37, 16), (g' 38, 16), (g' 39, 16), (g' 40, 16)] = _
    simp only [List.map_cons, List.map_nil, vL_addr, spL_addr, g26', g27, g36, g37, g38, g39, g40, BitVec.add_zero]
  · intro p hp
    have hD : D = 848 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Loc.Ok] <;> omega
  · intro i j hi hj hij hro
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [Loc.Disj, node, q2] at hro ⊢; omega
  · intro q hq
    simp only [node, q2, List.mem_append] at hq
    rcases hq with hq | hq
    · unfold scrA at hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      obtain ⟨n, hn, rfl⟩ : ∃ n : Nat, n < 8 ∧ j = (n : Int) := by simpa using hj
      exact (ev_spW hn h02).trans (congrArg (· + _) ((bq 1 (26, 64) rfl).trans g26').symm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · show (spAdd (sh4 (.var 31))).eval E2 = E2.base 2 + BitVec.ofInt 64 (-32)
      rw [ev_spAdd h02, ev_sh4 (show (Sym.var 31).eval E2 = _ from g31) (by omega), bq 2 (27, 64) rfl, g27,
        ← rs_el m0 (hl cur), show 16 * (hl cur + 2) = 16 * hl cur + 32 by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc, BitVec.add_assoc (_ + BitVec.ofNat 64 (16 * hl cur)),
        show BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32) = 0#64 by decide, BitVec.add_zero]
    · exact (bq 3 (36, 16) rfl).symm.trans (ofInt0 _).symm
    · exact (bq 4 (37, 16) rfl).symm.trans (ofInt0 _).symm
    · exact (bq 5 (38, 16) rfl).symm.trans (ofInt0 _).symm
    · exact (bq 6 (39, 16) rfl).symm.trans (ofInt0 _).symm
    · exact (bq 7 (40, 16) rfl).symm.trans (ofInt0 _).symm
  · intro q hq
    simp only [node, q2, List.mem_singleton] at hq
    subst hq
    refine alignR (show E2.regions[1]? = some (g' 26, 64) from rfl) ?_
    rw [g26']; exact sp_align16 hpre hS

/-- **The second `sort4_stable`'s stores**: both halves' first four sorted in the scratch, then the left half's
insertion from `4`, or (`h = 4`) the left half sorted, the right half's. -/
theorem q2_step (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 q2 (fact rt S σ xs m0 2) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 2 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨⟨hB, ⟨e20, e21, h33⟩, h8, h16, hv, e31⟩, hsc3, e36, e37, e38, e39, e40⟩, hpA⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hh : hl cur = cur.length / 2 := rfl
  have hlen : pre.length + cur.length = xs.length := by simpa using hB.2.2.2.1.length_eq
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltI keyR cur) 0
  obtain ⟨m1, m2, m3, m4⟩ := s4_lt (ltI keyR cur) (hl cur)
  set E := q2.envAt k g st.data with hE
  have rg : ∀ r j, q2.rs[r]? = some (j, 16) → E.regions[r]? = some (g j, 16) := fun r j h => by rw [reg_at, h]; rfl
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := base_fr hA
  have al : ∀ x r o, q2.S.aliases.lookup x = some (r, o) → x.eval E = E.base r + BitVec.ofInt 64 o :=
    hA.m.aliases
  have v31 : (Sym.var 31).eval E = BitVec.ofNat 64 (hl cur) := e31
  have v21 : (Sym.var 21).eval E = BitVec.ofNat 64 cur.length := e21
  have g26 : g 26 = sp m0 := by
    have := al (.ptr 0 (-776 + 8 * ((0 : Nat) : Int))) 1 (8 * ((0 : Nat) : Int)) (by decide)
    rw [Env.base_eq (show E.regions[1]? = some (g 26, 64) by rw [reg_at]; rfl), ev_spW (by decide) (by
      rw [r0, e17])] at this
    simpa using this.symm
  have g27 : g 27 = el (sp m0) (hl cur) := by
    have := al (spAdd (sh4 (.var 31))) 2 (-32) (by decide)
    rw [Env.base_eq (show E.regions[2]? = some (g 27, 64) by rw [reg_at]; rfl), ev_spAdd r0,
      ev_sh4 v31 (by omega), e17] at this
    rw [← rs_el m0 (hl cur), show 16 * (hl cur + 2) = 16 * hl cur + 32 by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, this, BitVec.add_assoc,
      show BitVec.ofInt 64 (-32) + BitVec.ofNat 64 32 = 0#64 by decide, BitVec.add_zero]
  have r1 : E.regions[1]? = some (sp m0, 64) := by rw [reg_at, ← g26]; rfl
  have r2 : E.regions[2]? = some (el (sp m0) (hl cur), 64) := by rw [reg_at, ← g27]; rfl
  have r3 := rg 3 36 rfl
  have r4 := rg 4 37 rfl
  have r5 := rg 5 38 rfl
  have r6 := rg 6 39 rfl
  have r7 := rg 7 40 rfl
  rw [e36] at r3
  rw [e37] at r4
  rw [e38] at r5
  rw [e39] at r6
  rw [e40] at r7
  -- numbers
  have hV0 := el_v_nat hpre hB.2.2.2.1 (i := 0) (by omega)
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  rw [el_zero] at hV0 hR0
  replace hV0 : (vC m0 pre).toNat = _ := hV0
  have pr := fun i (hi : i < cur.length) => run_get hv hi
  have z : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  -- the presorted halves
  have hL : Ins keyR (srcL cur) (grp keyR cur 0 ++ (srcL cur).drop 4) 4 :=
    SmallP.ins_grp (by simp only [srcL, List.length_take]; omega) fun j hj => SmallP.srcL_get (by
      simp only [srcL, List.length_take]; omega)
  have hR : Ins keyR (srcR cur) (grp keyR cur (hl cur) ++ (srcR cur).drop 4) 4 :=
    SmallP.ins_grp (by simp only [srcR, List.length_drop]; omega) fun j _ => SmallP.srcR_get
  have tL := List.take_left' (SmallP.grp_length keyR cur 0) (l₂ := (srcL cur).drop 4)
  have tR := List.take_left' (SmallP.grp_length keyR cur (hl cur)) (l₂ := (srcR cur).drop 4)
  -- the leaf's memory
  have leaf : ∀ {st' : MachineState}, Match E wQ2.S0 st'.data →
      Base LeR rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧
        EAt st'.data (sp m0) (grp keyR cur 0) ∧ EAt st'.data (el (sp m0) (hl cur)) (grp keyR cur (hl cur)) := by
    intro st' hm
    obtain ⟨hB', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm (ww_of_edgeOk2 okQ2Lp) hB
    have hso := hm.sameOutside_within hA.wf wQ2w
    have hd : ∀ (a : BitVec 64) (M : List T),
        ((sp m0).toNat + 64 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ (sp m0).toNat + 48) →
        ((el (sp m0) (hl cur)).toNat + 64 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ (el (sp m0) (hl cur)).toNat) →
        ∀ q ∈ [(1, 48, 64), (2, 0, 64)], ∀ b n, E.regions[q.1]? = some (b, n) →
          b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
      intro a M h1 h2 q hq b n hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; dsimp only; omega
      · rw [r2, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; dsimp only; omega
    have hv' := keep_run hso hv (by omega) (hd _ _ (by omega) (by omega))
    have h3 := keep_run hso hsc3 (by simp only [List.length_take, SmallP.grp_length]; omega)
      (hd _ _ (by simp only [List.length_take, SmallP.grp_length]; omega) (by
        simp only [List.length_take, SmallP.grp_length]; omega))
    obtain ⟨c3, c4, c5', c6, c7⟩ := cQ2
    have hc5 : (c5 6 7).eval E =
        ltI keyR cur (s4 (ltI keyR cur) (hl cur)).2.2.1 (s4 (ltI keyR cur) (hl cur)).2.1 :=
      ev_c5 r6 r7 (pr _ (by omega)) (pr _ (by omega))
    have x3 := put_pair hm r1 c3 (by omega) r3 (o' := 0) (by rw [z]; exact pr _ (by omega))
    have y0 := put_pair hm r2 c4 (by omega) r4 (o' := 0) (by rw [z]; exact pr _ (by omega))
    have y1 := put_sel hm r2 c5' (by omega) r6 r7 (pr _ (by omega)) (pr _ (by omega))
    have y2 := put_sel hm r2 c6 (by omega) r7 r6 (pr _ (by omega)) (pr _ (by omega))
    have y3 := put_pair hm r2 c7 (by omega) r5 (o' := 0) (by rw [z]; exact pr _ (by omega))
    rw [hc5, ← apply_ite (cur.getD · default)] at y1 y2
    refine ⟨hB', hv', ?_, ?_⟩
    · rw [SmallP.grp_s4] at h3 ⊢
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      match i, hi with
      | 0, _ => exact h3 0 (by simp)
      | 1, _ => exact h3 1 (by simp)
      | 2, _ => exact h3 2 (by simp)
      | 3, _ => exact x3
    · rw [SmallP.grp_s4]
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      match i, hi with
      | 0, _ => exact y0
      | 1, _ => exact y1
      | 2, _ => exact y2
      | 3, _ => exact y3
  have hσ : ∀ σ' l, gsOk σ' l = true → (∀ q ∈ idG [20, 21, 31] ++ [(30, Sym.lit 4),
      (32, .bin .sub .W64 (.var 21) (.var 31))], q ∈ l) →
      gOf σ' E 20 = vC m0 pre ∧ gOf σ' E 21 = BitVec.ofNat 64 cur.length ∧ gOf σ' E 31 = BitVec.ofNat 64 (hl cur) ∧
        gOf σ' E 30 = BitVec.ofNat 64 4 ∧ gOf σ' E 32 = BitVec.ofNat 64 (cur.length - hl cur) := by
    intro σ' l h hsub
    refine ⟨(gOf_of h (hsub (20, .var 20) (by decide)) E).trans e20,
      (gOf_of h (hsub (21, .var 21) (by decide)) E).trans e21,
      (gOf_of h (hsub (31, .var 31) (by decide)) E).trans e31,
      gOf_of h (hsub (30, .lit 4) (by decide)) E,
      (gOf_of h (hsub (32, .bin .sub .W64 (.var 21) (.var 31)) (by decide)) E).trans ?_⟩
    rw [SmallP.ev_sub, v21, v31, ofNat_sub_le (by omega) (by omega)]
  refine At2.walk hp hA (cuts := cutsS) (jt := rngJt) wQ2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `4 < h`: the left half's insertion from `4`
    have h4 : 4 < hl cur := by
      have : (SBool.cmp .ult .W64 (.lit 4) (.var 31)).eval E = true := hc.1
      rw [SmallP.c_lt4 v31 (by omega)] at this
      exact of_decide_eq_true this
    obtain ⟨hB', hv', hL4, hR4⟩ := leaf hm
    obtain ⟨g20, g21, g31, g30, g32⟩ := hσ _ _ gQ2Lp (by decide)
    exact .done _ (Next.to 4 (into_lp hpre hS hA rfl rfl hpA hm hpc okQ2Lp ⟨hB', ⟨g20, g21, h33⟩, by omega, hv',
      4, _, _, ⟨⟨by omega, by omega, hR, by rw [tR]; exact hR4, g30, g31, g32⟩, hL, by rw [tL]; exact hL4⟩, h4⟩)
      (μ_rank (by decide) _ _ _ _))
  · -- `h = 4`: the left half sorted, the right half's insertion
    have h4 : hl cur = 4 := by
      have : (SBool.cmp .ult .W64 (.lit 4) (.var 31)).eval E = false := hc.1
      rw [SmallP.c_lt4 v31 (by omega)] at this
      have := of_decide_eq_false this
      omega
    obtain ⟨hB', hv', hL4, hR4⟩ := leaf hm
    obtain ⟨g20, g21, g31, g30, g32⟩ := hσ _ _ gQ2Rp (by decide)
    have hsl4 : (srcL cur).length = 4 := by simp only [srcL, List.length_take]; omega
    obtain ⟨hperm, hsort⟩ := SmallP.ins_done (key := keyR) (L := grp keyR cur 0) (by
      rw [hsl4]
      have := hL
      rwa [List.drop_of_length_le (by omega), List.append_nil] at this)
    exact .done _ (Next.to 8 (into_rp hpre hS hA rfl rfl hpA hm hpc okQ2Rp gQ2Rp (by decide) ⟨hB', ⟨g20, g21, h33⟩,
      by omega, hv', ⟨4, _, by omega, by omega, hR, by rw [tR]; exact hR4, g30, g31, g32⟩, _, hperm, hsort, hL4⟩)
      (μ_rank (by decide) _ _ _ _))

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
