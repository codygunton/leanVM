module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstEvalWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EvalStep
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstPad
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The first table's sums in the field (x86-64)

- `FirstR`: what the code from `5638` to round `4` has of the state before it, without the words of the frame that it uses again;
- `FirstEvd`: the first `q` sums are evaluated;
- `FirstSummed.evals`: from `5638` to `5878`: all eight.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ToRound
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **What the code after the first table's sums has of the state before it.** -/
structure FirstR [Kraken.Labels] (a : LayerArgs) (m0 : MachineData) (P : Ptrs3) (x : LayerState) (padsW : Array WRow) (cw eb : BitVec 64) (m : MachineData) : Prop where
  words0 : Words0 a m0 P.toPtrs1 m
  words1 : Words1 a m0 m
  words3 : Words3 a m0 P.toPtrs2 x m
  words4 : FW m0 m 832 P.sums.toNat ∧ (FW m0 m 1136 72 ∧ FW m0 m 1144 P.eval.toNat) ∧ (FW m0 m 1160 14400 ∧ FW m0 m 1168 P.split.toNat) ∧ FW m0 m 1184 4800 ∧ FW m0 m 1192 P.consts.toNat
  field : FieldOk a m0 P.toPtrs2 x.s m
  roundOk : RoundOk a m0 P x.s m
  kappa : KarAt m.dmem (lf m0 1648) (lf m0 1840) (lf m0 1664) (kappaOf x.s) ∧ FW m0 m 1000 (toF (kappaOf x.s)).c2.toNat
  value : ElemAt m.dmem (lf m0 1888) (x.value a.claim)
  lenX : x.rs.length = 4 ∧ 4 ≤ a.claim.point.length
  sizes : a.table.2 = 7200 * nRows a ∧ a.pads.2 = 9600
  layout : FW m0 m 800 (firstL a).m ∧ FW m0 m 288 (firstL a).live ∧ FW m0 m 456 2
  powers : FW m0 m 432 cw.toNat
  scratch : FW m0 m 1824 (reg m0 .rcx).toNat
  nRest : FW m0 m 1056 (a.claim.point.length - 5)
  halves : (FW m0 m 1040 (half a false).1.toNat ∧ FW m0 m 816 (half a false).2) ∧ FW m0 m 848 (half a true).1.toNat ∧ FW m0 m 656 (half a true).2
  padRows : RowsAt m.dmem a.pads.1 padsW 2
  group : FW m0 m 1120 (min (firstL a).m 4)
  eq : FW m0 m 1248 (2 ^ (firstPt a).length) ∧ FW m0 m 1256 eb.toNat

/-- The frame's ranges that it speaks of. -/
abbrev firstS : List (Nat × Nat) := words0R ++ words1R ++ words3R ++ fieldR ++ roundR ++ [(832, 840), (1136, 1152), (1160, 1176), (1184, 1200), (1648, 1680), (1840, 1856), (1000, 1008), (1888, 1912),
  (800, 808), (288, 296), (456, 464), (432, 440), (1824, 1832), (1056, 1064), (1040, 1048), (816, 824), (848, 856), (656, 664), (1120, 1128), (1248, 1264)]

/-- Value `q` of the first table's pass. -/
def firstVal (a : LayerArgs) (d : Nat) (x : LayerState) (padsW : Array WRow) (q : Nat) : E := evalSums x.s (firstAll a d x padsW ⟨q % 8, Nat.mod_lt _ (by decide)⟩)

/-- **The first `q` sums are evaluated**: their low limbs are in vector registers, the high ones in registers or in the frame. Conditions not shown together. -/
structure FirstEvd [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (x : LayerState) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (cw eb : BitVec 64) (q : Nat) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (firstBl a P cw eb) sp pf pv σ 16 m
  keep : FirstR a m0 P x padsW cw eb m
  sums : SumsF m0 m.dmem 11456 (firstAll a d x padsW)
  rows : RowsAt m.dmem (half a false).1 (firstRows a d x) (firstL a).len
  r15 : 0 < q → reg m .r15 = a.pb.1
  regs : 0 < q → q < 8 → reg m .rax = P.eval ∧ reg m .rcx = 442368#64
  lows : ∀ p < q, lane64 (m.zmms.get512 (fvV p)) 0 = (toF (firstVal a d x padsW p)).c0 ∧ lane64 (m.zmms.get512 (fvV p)) 1 = (toF (firstVal a d x padsW p)).c1
  highs : ∀ p < q, if fvS p ≤ q then FW m0 m (fvW p) (toF (firstVal a d x padsW p)).c2.toNat else reg m (fvR p) = (toF (firstVal a d x padsW p)).c2

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {a : LayerArgs} {m0 m m' : MachineData} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {cw eb : BitVec 64} {W : List (Nat × Nat)}

theorem FirstL.toR (H : FirstL a m0 P x padsW cw eb m) : FirstR a m0 P x padsW cw eb m :=
  ⟨H.words0, H.words1, H.words3, H.words4, H.field, H.roundOk, H.kappa, H.value, H.lenX, H.sizes, H.layout', H.powers, H.scratch, H.nRest, H.halves, H.padRows, H.group, H.eq.1, H.eq.2.1⟩

/-- **The facts after a stretch** that keeps the objects but the tasks' weights and the powers, and writes none of their words. -/
theorem FirstR.eff (H : FirstR a m0 P x padsW cw eb m) {K : List Region} (E : Eff (a.call rt S m0) K W m.dmem m'.dmem) (hW : offR firstS W = true)
    (hK : ∀ b ∈ P.toPtrs2.blocks a.claim.point.length ++ [(P.eval, 442368), (P.split, 115200), (P.consts, 38400), (a.pads.1, 8 * a.pads.2)], b ∈ K) : FirstR a m0 P x padsW cw eb m' := by
  have hd : Same (FrB m0 firstS) m.dmem m'.dmem := E.fr hW
  have sf : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ firstS) → Same (FrB m0 R) m.dmem m'.dmem := fun hR q hq ↦ hd q (hq.mem hR)
  have sb : ∀ {L : List Region}, (∀ b ∈ L, b ∈ P.toPtrs2.blocks a.claim.point.length ++ [(P.eval, 442368), (P.split, 115200), (P.consts, 38400), (a.pads.1, 8 * a.pads.2)]) → Same (BlB L) m.dmem m'.dmem := fun hL ↦ E.bls fun b hb ↦ hK b (hL b hb)
  have hp : Same (InRange a.pads.1 76800) m.dmem m'.dmem := fun q hq ↦ E.blk (b := (a.pads.1, 8 * a.pads.2)) (hK _ (by simp)) q (by
    show InRange a.pads.1 (8 * a.pads.2) q
    rw [H.sizes.2]; exact hq)
  have t : ∀ {o v : Nat}, inR firstS o 8 = true → FW m0 m o v → FW m0 m' o v := fun h1 h2 ↦ fwSame hd h1 h2
  obtain ⟨w1, ⟨w2, w3⟩, ⟨w4, w5⟩, w6, w7⟩ := H.words4
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := H.halves
  exact {
    words0 := H.words0.congr (sf (by decide)), words1 := H.words1.congr (sf (by decide))
    words3 := H.words3.congr (by have := H.lenX; omega) (sf (by decide)) (E.blk (b := (P.point, 24 * a.claim.point.length)) (hK _ (by simp [Ptrs2.blocks])))
    words4 := ⟨t (by decide) w1, ⟨t (by decide) w2, t (by decide) w3⟩, ⟨t (by decide) w4, t (by decide) w5⟩, t (by decide) w6, t (by decide) w7⟩
    field := H.field.congr (sf (by decide)) (sb fun b hb ↦ by
      simp only [fieldBl, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> simp [Ptrs2.blocks])
    roundOk := H.roundOk.congr (sf (by decide)) (sb fun b hb ↦ by
      simp only [roundBl, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> simp [Ptrs2.blocks])
    kappa := ⟨H.kappa.1.congr hd (by decide), t (by decide) H.kappa.2⟩, value := H.value.congr hd (by decide), lenX := H.lenX, sizes := H.sizes
    layout := ⟨t (by decide) H.layout.1, t (by decide) H.layout.2.1, t (by decide) H.layout.2.2⟩
    powers := t (by decide) H.powers, scratch := t (by decide) H.scratch, nRest := t (by decide) H.nRest
    halves := ⟨⟨t (by decide) h1, t (by decide) h2⟩, t (by decide) h3, t (by decide) h4⟩
    padRows := fun z hz ↦ ⟨(H.padRows z hz).1, fun w hw ↦ wordSame hp ((H.padRows z hz).2 w hw) fun u hu ↦ by
      rw [Prove.add_add_ofNat, Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)⟩
    group := t (by decide) H.group
    eq := ⟨t (by decide) H.eq.1, t (by decide) H.eq.2⟩ }

omit [Kraken.Labels] in
/-- The objects that it speaks of are those of the stretch. -/
theorem firstK_r : ∀ b ∈ P.toPtrs2.blocks a.claim.point.length ++ [(P.eval, 442368), (P.split, 115200), (P.consts, 38400), (a.pads.1, 8 * a.pads.2)], b ∈ firstK a P cw eb := fun b hb ↦ by
  simp only [firstK, firstBl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
  tauto

end

section
variable [Host] {k S d : Nat} {rt : Runtime} {a : LayerArgs} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}
  {cw eb : BitVec 64} {q : Nat} {st : MachineState}

omit [Host] in
theorem fv_fr : ∀ q < 8, offR (firstS ++ [(11456, 12032)]) ((0, 16) :: (toFv q).fr) = true := by decide
omit [Host] in
theorem fv_old : ∀ q < 8, ∀ p < q, fvS p ≤ q → offR [(fvW p, fvW p + 8)] ((0, 16) :: (toFv q).fr) = true := by decide
omit [Host] in
theorem fv_new : ∀ q < 8, ∀ p < q, fvS p = q + 1 → p ∈ fvM q := by decide
omit [Host] in
theorem fv_own : ∀ q < 8, q + 1 < fvS q := by decide

/-- **One sum more.** -/
theorem FirstEvd.step (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d) (hq : q < 8)
    (H : FirstEvd rt S a d m0 lines P x padsW sp pf pv σ cw eb q st.data) (hpc : st.pc = Host.addrOf (k + fvP q)) :
    Eventually (step1 Host.exe) (fun st' ↦ FirstEvd rt S a d m0 lines P x padsW sp pf pv σ cw eb (q + 1) st'.data ∧ st'.pc = Host.addrOf (k + fvP (q + 1))) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ firstK a P cw eb, KeptB (a.call rt S m0) (firstBl a P cw eb) b := firstK_kept fun _ h ↦ h
  have hb : (P.eval, 442368) ∈ firstBl a P cw eb := by simp [firstBl]
  set env := sE st.data (a.call rt S m0) [] [] [(P.eval, 442368)] (Host.addrOf (k + 0)).toBitVec with hEnv
  have hb1 : env.base 1 = P.eval := Env.base_eq (n := 442368) rfl
  have hp1 : (Sym.ptr 1 0).eval env = P.eval := (BitVec.add_zero _).trans hb1
  have hv : ∀ t, 8 * t < 72 → (zW (11472 + 72 * q) t).eval env = BitVec.ofNat 64 (firstAll a d x padsW ⟨q % 8, Nat.mod_lt _ (by decide)⟩ t) := fun t ht ↦ by
    have ht : t < 9 := by omega
    show env.load 0 (11472 + 72 * q + 8 * t) 8 = _
    have := H.sums (9 * q + t) (by omega)
    rw [show (⟨(9 * q + t) / 9 % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨q % 8, Nat.mod_lt _ (by decide)⟩ from Fin.ext (by show (9 * q + t) / 9 % 8 = q % 8; omega), show (9 * q + t) % 9 = t by omega] at this
    rw [show 11472 + 72 * q + 8 * t = (11456 + 8 * (9 * q + t)) + 16 by omega]
    exact fl_eval (c := a.call rt S m0) this
  have hev : EvalAt env.mem0 (env.base 1) x.s 72 := by rw [hb1]; exact H.keep.roundOk.eval
  refine H.pt.walkS hp he hpc 0 (fx := []) (w := []) (r := [(P.eval, 442368)]) (fvRun hq) rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ no h) (fun b h ↦ List.mem_singleton.mp h ▸ H.pt.run.block_reg he hb) .nil
    (fun _ h ↦ no h) (Cfg.allOf_of_forall fun p hp' ↦ ?_) trivial trivial ?_ (Cfg.allOf_of_forall fun p hp' ↦ ?_) fun T hT s1 W p1 L1 ↦ ?_
  · unfold fvK at hp'
    split at hp'
    · cases hp'
    · rename_i h0
      obtain ⟨r1, r2⟩ := H.regs (by omega) hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact r1.trans hp1.symm
      · exact r2
  · split
    · exact ⟨kn_fr (c := a.call rt S m0) (o := 1152) (v := 72#64) H.keep.roundOk.lens.1, kn_fr (c := a.call rt S m0) (o := 1144) (v := (Sym.ptr 1 0).eval env) (by rw [hp1]; exact H.keep.words4.2.1.2), trivial⟩
    · trivial
  · rcases List.mem_append.mp hp' with hp' | hp'
    · simp only [fvA, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> exact align32 he (by decide) (by decide)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
      exact zI_lt (w := zW (11472 + 72 * q)) hv (Nat.le_refl _) (List.mem_range.mp hj)
  obtain rfl := List.mem_singleton.mp hT
  have E1 : Eff (a.call rt S m0) (firstK a P cw eb) ((0, 16) :: (toFv q).fr) st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  have hW := fv_fr q hq
  obtain ⟨e, z0, z1, z2, he'⟩ := zS_val (w := zW (11472 + 72 * q)) (q := 1) hv (Nat.le_refl _) hev 72 (Nat.le_refl _)
  have he' : e = firstVal a d x padsW q := he'
  rw [he'] at z0 z1 z2
  obtain ⟨S1, hm, hl⟩ := W.raw
  simp only [toFv, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨l0, l1⟩, l2⟩ := hl
  refine .done _ ⟨⟨p1, H.keep.eff E1 (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)) firstK_r,
    SumsF.keep (c := a.call rt S m0) H.sums E1 (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_right firstS hab)), first_rows H.keep.sizes.1 (first_room N) E1 H.rows,
    fun _ ↦ ?_, fun _ h7 ↦ ⟨?_, ?_⟩, fun p hp' ↦ ?_, fun p hp' ↦ ?_⟩, W.stop⟩
  · refine (W.regs (.r15, if q = 0 then fL 560 else .reg .r15) (by simp [toFv])).trans ?_
    by_cases h0 : q = 0
    · rw [ite_eq_left h0]; exact fl_eval64 (c := a.call rt S m0) H.keep.words1.point
    · rw [ite_eq_right h0]; exact H.r15 (by omega)
  · exact (W.regs (.rax, .ptr 1 0) (by simp [toFv, fvK, show q ≠ 7 by omega])).trans hp1
  · exact W.regs (.rcx, .lit 442368) (by simp [toFv, fvK, show q ≠ 7 by omega])
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hp' with h1 | rfl
    · obtain ⟨k0, k1⟩ := l2 p h1
      obtain ⟨o0, o1⟩ := H.lows p h1
      exact ⟨lane_eq hm (by decide) k0 o0, lane_eq hm (by decide) k1 o1⟩
    · exact ⟨lane_eq hm (by decide) l0 z0, lane_eq hm (by decide) l1 z1⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hp' with h1 | rfl
    · have hi := H.highs p h1
      rcases Nat.lt_trichotomy (fvS p) (q + 1) with h2 | h2 | h2
      · rw [ite_eq_left (by omega)] at hi ⊢
        exact fwSame (E1.fr (R := [(fvW p, fvW p + 8)]) (fv_old q hq p h1 (by omega))) (by simp [inR]) hi
      · rw [ite_eq_right (by omega)] at hi
        rw [ite_eq_left (by omega)]
        exact fw_of (c := a.call rt S m0) (W.wordS (r := 0) (o := fvW p + 16) (v := .reg (fvR p)) (List.mem_map.mpr ⟨p, fv_new q hq p h1 h2, rfl⟩) rfl hi)
      · rw [ite_eq_right (by omega)] at hi ⊢
        refine (W.regs (fvR p, .reg (fvR p)) (List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr h1, decide_eq_true h2⟩, rfl⟩))).trans hi
    · rw [ite_eq_right (by have := fv_own p hq; omega)]
      exact (W.regs (fvR p, zS 1 (zW (11472 + 72 * p)) 2 72) (by simp [toFv])).trans z2

/-- **The eight sums.** -/
theorem FirstSummed.evals (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d)
    (H : FirstSummed rt S a d m0 lines P x padsW sp pf pv σ cw eb (firstAll a d x padsW) st.data) (hpc : st.pc = Host.addrOf (k + 5638)) :
    Eventually (step1 Host.exe) (fun st' ↦ FirstEvd rt S a d m0 lines P x padsW sp pf pv σ cw eb 8 st'.data ∧ st'.pc = Host.addrOf (k + 5878)) st := by
  have all : ∀ q ≤ 8, Eventually (step1 Host.exe) (fun st' ↦ FirstEvd rt S a d m0 lines P x padsW sp pf pv σ cw eb q st'.data ∧ st'.pc = Host.addrOf (k + fvP q)) st := by
    intro q
    induction q with
    | zero => exact fun _ ↦ .done _ ⟨⟨H.pt, H.keep.toR, H.sums, H.rows, fun h ↦ absurd h (Nat.lt_irrefl 0), fun h ↦ absurd h (Nat.lt_irrefl 0), fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, hpc⟩
    | succ q ih => exact fun hq ↦ (ih (by omega)).bind fun s1 ⟨h1, h2⟩ ↦ h1.step hp he N hq h2
  exact all 8 (Nat.le_refl _)

end

end

#guard_axioms FirstR.eff
#guard_axioms FirstSummed.evals

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
