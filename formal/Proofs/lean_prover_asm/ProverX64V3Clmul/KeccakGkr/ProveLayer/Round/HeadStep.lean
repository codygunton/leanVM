module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Lookup
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.HeadWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Cuts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Input
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Calls
import ProverAsm.Heavy

/-!
# A round's coefficients (x86-64)

`HeadCut.step`: from `.L570` (`6363`) to `.L596` (`6702`) where the coordinate is not zero, or to `6546` (`MidCut`): the values at `0` and infinity are the coefficients `0` and `2`, and the claim's value gives the one
between them by the coordinate's inverse, `m · N⁻¹` with `m = φ(r) · φ²(r)` and the norm `N = r · m`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees (toF toE_toF WRow TailStateW)
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpec)
open ProverX64V3Clmul.Field.Inv (invStack)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

@[expose] public section

/-- The frame's ranges of the values at `0` and infinity. -/
abbrev valR : List (Nat × Nat) := [(192, 208), (256, 272), (352, 360), (512, 520)]

/-- **What the steps from `HeadCut` to the coefficients keep.** -/
structure HeadKeep [Host] (a : LayerArgs) (m0 : MachineData) (P : Ptrs3) (h : Bool) (x : LayerState) (tw : TailStateW) (padsW : Array WRow) (m : MachineData) : Prop where
  held : RdHeld a m0 P h x tw.bound tw padsW m
  quad : QuadOk m0 tw.quad m
  v0 : SplitAt m.dmem (lf m0 192) (lf m0 512) tw.values.1
  v1 : SplitAt m.dmem (lf m0 256) (lf m0 352) tw.values.2
  r12 : reg m .r12 = lf m0 1680
  r13 : ∀ q, tw.quad = some q → reg m .r13 = (toF q.q02).c2
  r15 : reg m .r15 = a.pb.1

/-- **The coefficients by the coordinate's inverse** (`6702`, or `6546` where the coordinate is zero). Conditions not shown together. -/
structure MidCut [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (base : PackState)
    (tw : TailStateW) (ts : TailState) (padsW : Array WRow) (pads : Array ProverAsm.Model.KeccakGkr.Layer.Row) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 m
  range : 4 ≤ i ∧ i < a.claim.point.length
  keep : HeadKeep a m0 P h x tw padsW m
  r14 : reg m .r14 = BitVec.ofNat 64 (i + 1)
  round : FW m0 m 384 i ∧ FW m0 m 96 (3 * (i + 1))
  c0 : SplitAt m.dmem (lf m0 1312) (lf m0 1328) tw.values.1
  c1 : SplitAt m.dmem (lf m0 1336) (lf m0 1352) ((x.value a.claim + tw.values.1) * (a.claim.point.getD i 0)⁻¹ + tw.values.2)
  c2 : SplitAt m.dmem (lf m0 1360) (lf m0 1376) tw.values.2
  model : RdModel a d i x base tw ts padsW pads sp pf

end

public section

/-! ## The coordinate's inverse -/

theorem F192.add_zero (x : F192) : x.add ⟨0, 0, 0⟩ = x := by
  cases x
  simp [F192.add]

theorem valE_mul (el : Nat → F192) (x y : Nat) : valE el [.m [x] [y]] = mul (el x) (el y) := by
  simp only [valE, It.val, sumE, List.foldr_cons, List.foldr_nil, F192.add_zero]

/-- The numerator of the inverse: the product of the two conjugates. -/
@[expose] def conj (f : F192) : F192 := mul f.frobenius f.frobenius.frobenius

/-- The inverse: the numerator by the norm's inverse. -/
@[expose] def invF (f : F192) : F192 := mul (conj f) ⟨inv64 (mul f (conj f)).c0, 0, 0⟩

theorem toE_invF (f : F192) : (invF f).toE = f.toE⁻¹ := by
  rw [← toE_inv64, inv, toE_mulBase_eq_mul, invF, toE_mul]
  refine congrArg (_ * ·) ?_
  rw [ofK_def]
  rfl

/-- The coordinate and its conjugates. -/
@[expose] def el1 (f : F192) : Nat → F192
  | 0 => f
  | 1 => f.frobenius
  | 2 => f.frobenius.frobenius
  | _ => ⟨0, 0, 0⟩

theorem el1_frob (f : F192) (i : Nat) : limbN (el1 f) i = xorN (limbN (el1 f)) (frobD i) := by
  by_cases h : i < 9
  · interval_cases i
    · exact (xorN_one (el1 f) 0).symm
    · exact (xorN_one (el1 f) 1).symm
    · exact (xorN_one (el1 f) 2).symm
    · exact (xorN_one (el1 f) 0).symm
    · exact (xorN_one (el1 f) 2).symm
    · exact (xorN_two (el1 f) 1 2).symm
    · exact (xorN_one (el1 f) 0).symm
    · exact (xorN_two (el1 f) 1 2).symm
    · refine Eq.trans ?_ (xorN_one (el1 f) 1).symm
      show f.c2 ^^^ (f.c1 ^^^ f.c2) = f.c1
      rw [BitVec.xor_comm f.c1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · have e : frobD i = [i] := by
      unfold frobD
      split <;> first | omega | rfl
    rw [e, xorN_one]

/-- Two elements of a walk. -/
@[expose] def el2 (f g : F192) : Nat → F192
  | 0 => f
  | 1 => g
  | _ => ⟨0, 0, 0⟩

theorem el2_scalar (f : F192) (v : BitVec 64) (i : Nat) : limbN (el2 f ⟨v, 0, 0⟩) i = xorN (limbN (el2 f ⟨v, 0, 0⟩)) (ivD i) := by
  unfold ivD
  split
  · rename_i h
    rcases h with rfl | rfl <;> rfl
  · rw [xorN_one]

/-- The elements of the last walk: the inverse, the value, the values at `0` and infinity. -/
@[expose] def el4 (z : F192) (v v0 v1 : E) : Nat → F192
  | 0 => z
  | 1 => toF v
  | 2 => toF v0
  | 3 => toF v1
  | _ => ⟨0, 0, 0⟩

theorem el4_vals (f : F192) (v v0 v1 : E) : (valE (el4 (invF f) v v0 v1) [.s [2]]).toE = v0 ∧ (valE (el4 (invF f) v v0 v1) [.m [1, 2] [0], .s [3]]).toE = (v + v0) * f.toE⁻¹ + v1 ∧
    (valE (el4 (invF f) v v0 v1) [.s [3]]).toE = v1 := by
  have z : (⟨0, 0, 0⟩ : F192).toE = 0 := toE_zero
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [valE, It.val, sumE, List.foldr_cons, List.foldr_nil, toE_add, toE_mul, z, _root_.add_zero, el4, toE_toF, toE_invF]

/-! ## Words -/

theorem tri_toNat {n : Nat} : (BitVec.ofNat 64 n + BitVec.ofNat 64 n * 2#64) * 8#64 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem tri_toNat' {n : Nat} : BitVec.ofNat 64 n + BitVec.ofNat 64 n * 2#64 = BitVec.ofNat 64 (3 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

variable [Host] {rt : Runtime} {S : Nat} {a : LayerArgs} {d i k : Nat} {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {base : PackState}
  {tw : TailStateW} {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}

omit [Host] in
/-- A word that a walk wrote in the frame, by the code's offset. -/
theorem fw_of {c : LCall} {o n : Nat} (h : WordAt m'.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 n) : FW c.m0 m' o n := by
  show WordAt _ (lf c.m0 o) 8 n
  rw [lf_eq]
  exact h

theorem HeadKeep.next (he : LEntry (a.call rt S m0)) (H : HeadKeep a m0 P h x tw padsW m) (R : LRun (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ m) {r : Nat} {dr : List (Nat × Nat)}
    (L : LSt (a.call rt S m0).dc r (Keep (a.call rt S m0) σ m.dmem) dr m σ m') (hR : offR (heldR ++ quadR ++ valR) dr = true) (hr : ∀ r ∈ [Reg64.r12, .r13, .r15], reg m' r = reg m r) :
    HeadKeep a m0 P h x tw padsW m' := by
  have hR' : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ heldR ++ quadR ++ valR) → offR R dr = true := fun h ↦ List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hR ab (h ab hab)
  have hv := L.sameFr (c := a.call rt S m0) rfl (hR' (R := valR) fun _ h ↦ List.mem_append_right _ h)
  exact ⟨H.held.lst he R (fun _ h ↦ h) L (hR' fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)) fun _ h _ ↦ h,
    H.quad.congr (L.sameFr (c := a.call rt S m0) rfl (hR' fun _ h ↦ List.mem_append_left _ (List.mem_append_right _ h))), H.v0.congr hv (by decide) (by decide) (by decide),
    H.v1.congr hv (by decide) (by decide) (by decide), (hr _ (by simp)).trans H.r12, fun q hq ↦ (hr _ (by simp)).trans (H.r13 q hq), (hr _ (by simp)).trans H.r15⟩

/-- At `6425`: the conjugates' product. -/
structure HeadA (a : LayerArgs) (i : Nat) (m0 : MachineData) (v : E) (f : F192) (m : MachineData) : Prop where
  r14 : reg m .r14 = BitVec.ofNat 64 (3 * i)
  round : FW m0 m 384 i
  val : FW m0 m 96 (toF v).c0.toNat ∧ FW m0 m 104 (toF v).c1.toNat ∧ reg m .rbx = (toF v).c2
  r : lane64 (m.zmms.get512 .mm0) 0 = f.c0 ∧ lane64 (m.zmms.get512 .mm2) 1 = f.c1 ∧ lane64 (m.zmms.get512 .mm1) 0 = f.c2 ∧ lane64 (m.zmms.get512 .mm3) 1 = f.c1 ^^^ f.c2
  num : lane64 (m.zmms.get512 .mm6) 0 = (conj f).c0 ∧ lane64 (m.zmms.get512 .mm6) 1 = (conj f).c1 ∧ reg m .rdi = (conj f).c2
  red : lane64 (m.zmms.get512 .mm11) 0 = BitVec.ofNat 64 gSpillLo ∧ lane64 (m.zmms.get512 .mm11) 1 = BitVec.ofNat 64 gSpillHi

/-- At `6450`: the norm's inverse. -/
structure HeadB (a : LayerArgs) (i : Nat) (m0 : MachineData) (v : E) (f : F192) (m : MachineData) : Prop where
  r14 : reg m .r14 = BitVec.ofNat 64 (3 * i)
  round : FW m0 m 384 i
  val : FW m0 m 96 (toF v).c0.toNat ∧ FW m0 m 104 (toF v).c1.toNat ∧ reg m .rbx = (toF v).c2
  num : FW m0 m 736 (conj f).c0.toNat ∧ FW m0 m 744 (conj f).c1.toNat ∧ FW m0 m 480 (conj f).c2.toNat ∧ FW m0 m 488 0
  rax : reg m .rax = inv64 (mul f (conj f)).c0

/-- At `6478`: the coordinate's inverse. -/
structure HeadC (a : LayerArgs) (i : Nat) (m0 : MachineData) (v : E) (f : F192) (m : MachineData) : Prop where
  rcx : reg m .rcx = a.pb.1 + BitVec.ofNat 64 (24 * i)
  round : FW m0 m 384 i
  val : FW m0 m 96 (toF v).c0.toNat ∧ FW m0 m 104 (toF v).c1.toNat ∧ reg m .rbx = (toF v).c2
  z : lane64 (m.zmms.get512 .mm1) 0 = (invF f).c0 ∧ lane64 (m.zmms.get512 .mm1) 1 = (invF f).c1 ∧ reg m .rsi = (invF f).c2
  red : lane64 (m.zmms.get512 .mm8) 0 = BitVec.ofNat 64 gSpillLo ∧ lane64 (m.zmms.get512 .mm8) 1 = BitVec.ofNat 64 gSpillHi

/-- The value of a limb that a lane has. -/
theorem lane_limb {c : LCall} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {s : SState} (hm : Match (arE m c rs ret) s m') {r : RegMm} {j n : Nat} {D : Nat → List Nat} {at_ : List (Sym × List Nat)} {its : List It}
    {el : Nat → F192} (ha : AtOk (arE m c rs ret) el at_) (hD : ∀ i, limbN el i = xorN (limbN el) (D i)) (hj : j < 8) (hn : n < 3) (h : laneIs s r j (isLimbD D at_ its n) = true) :
    lane64 (m'.zmms.get512 r) j = limb (valE el its) n := by
  obtain ⟨v, hv, e⟩ := laneIs_get h hj hm
  rw [e, isLimbD_sound hD ha hn hv]

theorem reg_limb {c : LCall} {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {s : SState} (hm : Match (arE m c rs ret) s m') {r : Reg64} {n : Nat} {D : Nat → List Nat} {at_ : List (Sym × List Nat)} {its : List It}
    {el : Nat → F192} (ha : AtOk (arE m c rs ret) el at_) (hD : ∀ i, limbN el i = xorN (limbN el) (D i)) (hn : n < 3) (h : regIs s r (isLimbD D at_ its n) = true) :
    reg m' r = limb (valE el its) n := by
  obtain ⟨v, hv, e⟩ := regIs_get h hm
  rw [e, isLimbD_sound hD ha hn hv]

theorem lane_eq {env : Env} {s : SState} (hm : Match env s m') {r : RegMm} {j : Nat} {w : Sym} {y : BitVec 64} (hj : j < 8) (h : laneIs s r j (· = w) = true) (hw : w.eval env = y) : lane64 (m'.zmms.get512 r) j = y := by
  obtain ⟨v, hv, e⟩ := laneIs_get h hj hm
  rw [e, of_decide_eq_true hv, hw]

theorem HeadCut.keep (H : HeadCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ m) : HeadKeep a m0 P h x tw padsW m :=
  ⟨H.held, H.quad, H.v0, H.v1, H.regs.r12, H.regs.r13, H.regs.r15⟩

/-- The coordinate, as a region of a walk. -/
theorem coord (he : LEntry (a.call rt S m0)) {st : MachineState} (p : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 st.data) (hi : i < a.claim.point.length) {ret : BitVec 64} :
    Reg1 (a.call rt S m0).dc st.data (a.pb.1 + BitVec.ofNat 64 (24 * i), 24) ∧
      (Sym.load 2 0 8).eval (arE st.data (a.call rt S m0) [(a.pb.1 + BitVec.ofNat 64 (24 * i), 24)] ret) = (toF (a.claim.point.getD i 0)).c0 ∧
      (Sym.load 2 8 8).eval (arE st.data (a.call rt S m0) [(a.pb.1 + BitVec.ofNat 64 (24 * i), 24)] ret) = (toF (a.claim.point.getD i 0)).c1 ∧
      (Sym.load 2 16 8).eval (arE st.data (a.call rt S m0) [(a.pb.1 + BitVec.ofNat 64 (24 * i), 24)] ret) = (toF (a.claim.point.getD i 0)).c2 := by
  obtain ⟨⟨e0, e1, e2⟩, hr⟩ := p.run.pointAt he p.rsp p.df (i := i) hi
  refine ⟨hr, eval_load64 (r := 2) (off := 0) ?_, eval_load64 (r := 2) (off := 8) (wordAt_of_kw e1), eval_load64 (r := 2) (off := 16) (wordAt_of_kw e2)⟩
  exact (BitVec.add_zero (a.pb.1 + BitVec.ofNat 64 (24 * i))).symm ▸ wordAt_of_kw e0

/-- **To `6425`.** -/
theorem HeadCut.stepA (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {st : MachineState} (H : HeadCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st.data)
    (hpc : st.pc = Host.addrOf (k + 6363)) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6425) ∧ Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 st'.data ∧
      HeadKeep a m0 P h x tw padsW st'.data ∧ HeadA a i m0 (x.value a.claim) (toF (a.claim.point.getD i 0)) st'.data) st := by
  obtain ⟨hr, l0, l1, l2⟩ := coord he H.pt H.range.2 (i := i) (ret := (Host.addrOf (k + 0)).toBitVec)
  set f := toF (a.claim.point.getD i 0) with hf
  set p := a.pb.1 + BitVec.ofNat 64 (24 * i) with hpd
  have er : (Sym.reg .r14).eval (arE st.data (a.call rt S m0) [(p, 24)] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 i := H.regs.r14
  refine H.pt.walkF hp he hpc 0 (rs := [(p, 24)]) haRun rfl (by decide) ⟨rfl, trivial⟩ (fun e h ↦ List.mem_singleton.mp h ▸ hr) trivial ⟨?_, trivial⟩
    ⟨vecOk_lit (fun _ _ ↦ rfl) H.red, trivial⟩ fun T hT st' W p' L ↦ ?_
  · show reg st.data .r15 + (reg st.data .r14 + reg st.data .r14 * 2#64) * 8#64 = p + BitVec.ofInt 64 0
    rw [H.regs.r14, H.regs.r15, tri_toNat]
    exact (BitVec.add_zero _).symm
  obtain rfl := List.mem_singleton.mp hT
  obtain ⟨s, hm, hl⟩ := W.raw
  simp only [toHA, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩, -⟩, q6⟩, q7⟩, q8⟩, q9⟩ := hl
  have hat : AtOk (arE st.data (a.call rt S m0) [(p, 24)] (Host.addrOf (k + 0)).toBitVec) (el1 f) rL :=
    .cons (l0.trans (xorN_one (el1 f) 0).symm) (.cons (l1.trans (xorN_one (el1 f) 1).symm) (.cons (l2.trans (xorN_one (el1 f) 2).symm) .nil))
  have hz : valE (el1 f) [.m [1] [2]] = conj f := valE_mul _ 1 2
  obtain ⟨c0, c1, c2⟩ := H.held.value
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, lf_add] at c1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, lf_add] at c2
  have w0 := fw_of (c := a.call rt S m0) (W.words (0, 400, .reg .r14) (by simp [toHA]))
  have w1 := fw_of (c := a.call rt S m0) (W.words (0, 112, fL 1888) (by simp [toHA]))
  have w2 := fw_of (c := a.call rt S m0) (W.words (0, 120, fL 1896) (by simp [toHA]))
  refine .done _ ⟨W.stop, p', H.keep.next he H.pt.run L (by decide) ?_, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨lane_eq hm (by decide) q3 l0, lane_eq hm (by decide) q6 l1, lane_eq hm (by decide) q4 l2, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨lane_eq hm (by decide) q8 rfl, lane_eq hm (by decide) q9 rfl⟩⟩⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact W.kept (by simp [toHA])
  · refine (W.regs (.r14, _) (by simp [toHA] : (Reg64.r14, Sym.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) ∈ toHA.regs)).trans ?_
    show reg st.data .r14 + reg st.data .r14 * 2#64 = _
    rw [H.regs.r14, tri_toNat']
  · rw [er, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have e : 24 * a.claim.point.length ≤ 2 ^ 64 := he.point_lt; have := H.range.2; omega)] at w0
    exact w0
  · rw [fL_eval (c := a.call rt S m0) (wordAt_of_kw c0)] at w1; exact w1
  · rw [fL_eval (c := a.call rt S m0) (wordAt_of_kw c1)] at w2; exact w2
  · exact (W.regs (.rbx, fL 1904) (by simp [toHA])).trans (fL_eval (c := a.call rt S m0) (wordAt_of_kw c2))
  · refine lane_eq hm (by decide) q7 ?_
    show (Sym.load 2 16 8).eval _ ^^^ (Sym.load 2 8 8).eval _ = _
    rw [l2, l1, BitVec.xor_comm]
  · exact (lane_limb hm hat (el1_frob f) (by decide) (by decide) q0).trans (by rw [hz]; rfl)
  · exact (lane_limb hm hat (el1_frob f) (by decide) (by decide) q1).trans (by rw [hz]; rfl)
  · exact (reg_limb hm hat (el1_frob f) (by decide) q2).trans (by rw [hz]; rfl)

/-- **The call of `F64::inv`**, to `6450`. -/
theorem HeadA.stepB (hinv : InvTablesSpec invStack) (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {st : MachineState}
    (p : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 st.data) (K : HeadKeep a m0 P h x tw padsW st.data) {v : E} {f : F192} (H : HeadA a i m0 v f st.data)
    (hpc : st.pc = Host.addrOf (k + 6425)) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6450) ∧ Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 st'.data ∧
      HeadKeep a m0 P h x tw padsW st'.data ∧ HeadB a i m0 v f st'.data) st := by
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2⟩⟩ := And.intro H.r H.num
  refine p.walkF hp he hpc 6450 (rs := []) hbRun rfl (by decide) trivial (by simp) trivial trivial ⟨vecOk_lit (fun _ _ ↦ rfl) H.red, trivial⟩ fun T hT s1 W p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  obtain ⟨s, hm, hl⟩ := W.raw
  have hat : AtOk (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 6450)).toBitVec) (el2 f (conj f)) nmL :=
    .cons (a0.trans (xorN_one (el2 f (conj f)) 0).symm) (.cons (a1.trans (xorN_one (el2 f (conj f)) 1).symm) (.cons (a2.trans (xorN_one (el2 f (conj f)) 2).symm)
      (.cons (a3.trans (xorN_two (el2 f (conj f)) 1 2).symm) (.cons (b0.trans (xorN_one (el2 f (conj f)) 3).symm) (.cons (b1.trans (xorN_one (el2 f (conj f)) 4).symm)
        (.cons (b2.trans (xorN_one (el2 f (conj f)) 5).symm) .nil))))))
  have hrdi : reg s1.data .rdi = (mul f (conj f)).c0 := by
    obtain ⟨w, hw, e⟩ := regIs_get (S := s) (r := .rdi) hl hm
    rw [e, isLimb_sound hat (by decide) hw, valE_mul]
    rfl
  have S1 : Same (FrB m0 [(384, 392), (96, 112)]) st.data.dmem s1.data.dmem := L1.sameFr (c := a.call rt S m0) rfl (by decide)
  obtain ⟨hs1, hs2⟩ := W.stop
  refine p1.run.inv hinv he p1.rsp p1.df hs1 fun st' h1 h2 R L h3 ↦ ?_
  have c : AtCall k (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ ProverX64V3Clmul.Field.F64Inv.entryLabel 6450 s1 := ⟨p1, hs1, hs2⟩
  have q := c.back he h1 h2 (G := fun _ ↦ False) (D := fun _ ↦ False) (L.sub fun q hq ↦ hq.1) (fun q hq ↦ hq.elim id id |>.elim) R
  have S2 : Same (FrB m0 [(384, 392), (96, 112), (736, 752), (480, 496)]) s1.data.dmem st'.data.dmem := L.sameFr (c := a.call rt S m0) rfl (by decide)
  have w0 := fw_of (c := a.call rt S m0) (W.words (0, 752, .vreg .mm6 0) (by simp [toHB]))
  have w1 := fw_of (c := a.call rt S m0) (W.words (0, 760, .vreg .mm6 1) (by simp [toHB]))
  have w2 := fw_of (c := a.call rt S m0) (W.words (0, 496, .reg .rdi) (by simp [toHB]))
  have w3 := fw_of (c := a.call rt S m0) (W.words (0, 504, .lit 0) (by simp [toHB]))
  have g0 : (Sym.vreg .mm6 0).eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 6450)).toBitVec) = (conj f).c0 := b0
  have g1 : (Sym.vreg .mm6 1).eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 6450)).toBitVec) = (conj f).c1 := b1
  have g2 : (Sym.reg .rdi).eval (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 6450)).toBitVec) = (conj f).c2 := b2
  rw [g0] at w0
  rw [g1] at w1
  rw [g2] at w2
  have kr : ∀ r ∈ [Reg64.r12, .r13, .r15, .r14, .rbx], reg st'.data r = reg st.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (h2 _ rfl).trans (W.kept (by simp [toHB]))
  refine .done _ ⟨q.pc, q.toBase, ?_, ⟨(kr _ (by simp)).trans H.r14, fwSame S2 (by decide) (fwSame S1 (by decide) H.round),
    ⟨fwSame S2 (by decide) (fwSame S1 (by decide) H.val.1), fwSame S2 (by decide) (fwSame S1 (by decide) H.val.2.1), (kr _ (by simp)).trans H.val.2.2⟩,
    ⟨fwSame S2 (by decide) w0, fwSame S2 (by decide) w1, fwSame S2 (by decide) w2, fwSame S2 (by decide) w3⟩, h3.trans (by rw [hrdi])⟩⟩
  refine (K.next he p.run L1 (by decide) ?_).next he p1.run L (by decide) fun r hr ↦ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact W.kept (by simp [toHB])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact h2 _ rfl

/-- **The coordinate's inverse**, to `6478`. -/
theorem HeadB.stepC (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {st : MachineState}
    (p : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 st.data) (K : HeadKeep a m0 P h x tw padsW st.data) {v : E} {f : F192} (H : HeadB a i m0 v f st.data)
    (hpc : st.pc = Host.addrOf (k + 6450)) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6478) ∧ Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 st'.data ∧
      HeadKeep a m0 P h x tw padsW st'.data ∧ HeadC a i m0 v f st'.data) st := by
  refine p.walkF hp he hpc 0 (rs := []) hcRun rfl (by decide) trivial (by simp) trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  obtain ⟨s, hm, hl⟩ := W.raw
  simp only [toHC, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩ := hl
  obtain ⟨b0, b1, b2, b3⟩ := H.num
  set g := el2 (conj f) ⟨inv64 (mul f (conj f)).c0, 0, 0⟩ with hg
  have hat : AtOk (arE st.data (a.call rt S m0) [] (Host.addrOf (k + 0)).toBitVec) g ivL :=
    .cons ((fL_eval (c := a.call rt S m0) b0).trans (xorN_one g 0).symm) (.cons ((fL_eval (c := a.call rt S m0) b1).trans (xorN_one g 1).symm) (.cons ((fL_eval (c := a.call rt S m0) b2).trans (xorN_one g 2).symm)
      (.cons (fL_eval' (c := a.call rt S m0) b3) (.cons (H.rax.trans (xorN_one g 3).symm) .nil))))
  have hz : valE g [.m [0] [1]] = invF f := valE_mul _ 0 1
  have hD := el2_scalar (conj f) (inv64 (mul f (conj f)).c0)
  have S1 : Same (FrB m0 [(384, 392), (96, 112)]) st.data.dmem s1.data.dmem := L1.sameFr (c := a.call rt S m0) rfl (by decide)
  refine .done _ ⟨W.stop, p1, K.next he p.run L1 (by decide) ?_, ⟨?_, fwSame S1 (by decide) H.round, ⟨fwSame S1 (by decide) H.val.1, fwSame S1 (by decide) H.val.2.1, (W.kept (by simp [toHC])).trans H.val.2.2⟩,
    ⟨?_, ?_, ?_⟩, ⟨lane_eq hm (by decide) q3 rfl, lane_eq hm (by decide) q4 rfl⟩⟩⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact W.kept (by simp [toHC])
  · refine (W.regs (.rcx, .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r14) (.lit 8))) (by simp [toHC])).trans ?_
    show reg st.data .r15 + reg st.data .r14 * 8#64 = _
    rw [K.r15, H.r14, ← BitVec.ofNat_mul]
    congr 2
    omega
  · exact (lane_limb hm hat hD (by decide) (by decide) q0).trans (by rw [hz]; rfl)
  · exact (lane_limb hm hat hD (by decide) (by decide) q1).trans (by rw [hz]; rfl)
  · exact (reg_limb hm hat hD (by decide) q2).trans (by rw [hz]; rfl)

/-- The code's test of the coordinate. -/
theorem crC_eval {env : Env} {f : F192} (h0 : (Sym.load 2 0 8).eval env = f.c0) (h1 : (Sym.load 2 8 8).eval env = f.c1) (h2 : (Sym.load 2 16 8).eval env = f.c2) {nz : Bool} (h : crC.eval env = nz) :
    nz = true ↔ f ≠ ⟨0, 0, 0⟩ := by
  subst h
  show (!decide ((Sym.load 2 8 8).eval env ||| (Sym.load 2 0 8).eval env ||| (Sym.load 2 16 8).eval env = BitVec.ofNat 64 0)) = true ↔ _
  rw [h0, h1, h2]
  cases f with | mk x y z =>
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, F192.mk.injEq, not_iff_not]
  constructor
  · intro h
    obtain ⟨h, hz⟩ := BitVec.or_eq_zero_iff.mp h
    obtain ⟨hy, hx⟩ := BitVec.or_eq_zero_iff.mp h
    exact ⟨hx, hy, hz⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- **The coefficients**, to `6702` or `6546`. -/
theorem HeadC.stepD (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {st : MachineState}
    (p : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 st.data) (K : HeadKeep a m0 P h x tw padsW st.data)
    (H : HeadC a i m0 (x.value a.claim) (toF (a.claim.point.getD i 0)) st.data) (hi : 4 ≤ i ∧ i < a.claim.point.length) (hM : RdModel a d i x base tw ts padsW pads sp pf)
    (hpc : st.pc = Host.addrOf (k + 6478)) : Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 6702) ∧ a.claim.point.getD i 0 ≠ 0 ∨ st'.pc = Host.addrOf (k + 6546) ∧ a.claim.point.getD i 0 = 0) ∧
      MidCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st'.data) st := by
  obtain ⟨hr, l0, l1, l2⟩ := coord he p hi.2 (i := i) (ret := (Host.addrOf (k + 0)).toBitVec)
  refine p.walkF hp he hpc 0 (rs := [(a.pb.1 + BitVec.ofNat 64 (24 * i), 24)]) hdRun rfl (by decide) ⟨rfl, trivial⟩ (fun e h ↦ List.mem_singleton.mp h ▸ hr) trivial ⟨H.rcx.trans (BitVec.add_zero _).symm, trivial⟩
    ⟨vecOk_lit (fun _ _ ↦ rfl) H.red, trivial⟩ fun T hT s1 W p1 L1 ↦ ?_
  obtain ⟨nz, rfl⟩ : ∃ nz, T = toHD nz := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    exact hT.elim (fun e ↦ ⟨_, e⟩) fun e ↦ ⟨_, e⟩
  set r := a.claim.point.getD i 0 with hrd
  have hnz : nz = true ↔ r ≠ 0 := by
    rw [crC_eval l0 l1 l2 (W.conds (crC, nz) (List.mem_singleton_self _)), not_iff_not]
    constructor
    · intro e; rw [← toE_toF r, e, toE_zero]
    · rintro e; rw [e]; rfl
  obtain ⟨s, hm, hl⟩ := W.raw
  simp only [toHD, Bool.and_eq_true] at hl
  obtain ⟨⟨q0, q1⟩, q2⟩ := hl
  obtain ⟨⟨z0, z1, z2⟩, ⟨e0, e1, e2⟩⟩ := And.intro H.z H.val
  set g := el4 (invF (toF r)) (x.value a.claim) tw.values.1 tw.values.2 with hg
  have hat : AtOk (arE st.data (a.call rt S m0) [(a.pb.1 + BitVec.ofNat 64 (24 * i), 24)] (Host.addrOf (k + 0)).toBitVec) g cfL :=
    .append (.append (.append (.cons (z0.trans (xorN_one g 0).symm) (.cons (z1.trans (xorN_one g 1).symm) (.cons (z2.trans (xorN_one g 2).symm) .nil)))
      (.cons ((fL_eval (c := a.call rt S m0) e0).trans (xorN_one g 3).symm) (.cons ((fL_eval (c := a.call rt S m0) e1).trans (xorN_one g 4).symm) (.cons (e2.trans (xorN_one g 5).symm) .nil)))) (splL_ok (c := a.call rt S m0) rfl K.v0)) (splL_ok (c := a.call rt S m0) rfl K.v1)
  obtain ⟨y0, y1, y2⟩ := el4_vals (toF r) (x.value a.claim) tw.values.1 tw.values.2
  have S1 : Same (FrB m0 [(384, 392)]) st.data.dmem s1.data.dmem := L1.sameFr (c := a.call rt S m0) rfl (by cases nz <;> decide)
  have hlt := he.point_lt
  have hlt : 24 * a.claim.point.length ≤ 2 ^ 64 := hlt
  have enx : nxR.eval (arE st.data (a.call rt S m0) [(a.pb.1 + BitVec.ofNat 64 (24 * i), 24)] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (i + 1) := by
    show (fL 384).eval _ + 1#64 = _
    rw [fL_eval' (c := a.call rt S m0) H.round, BitVec.ofNat_add]
  have w0 := fw_of (c := a.call rt S m0) (W.words (0, 112, .bin .add .W64 nxR (.bin .mul .W64 nxR (.lit 2))) (List.mem_singleton_self _))
  have w1 : FW m0 s1.data 96 (3 * (i + 1)) := by
    have e : (Sym.bin .add .W64 nxR (.bin .mul .W64 nxR (.lit 2))).eval (arE st.data (a.call rt S m0) [(a.pb.1 + BitVec.ofNat 64 (24 * i), 24)] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (3 * (i + 1)) := by
      show nxR.eval _ + nxR.eval _ * 2#64 = _
      rw [enx, tri_toNat']
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hi.2; omega)] at w0
    exact w0
  refine .done _ ⟨?_, ⟨by cases nz <;> exact p1, hi, K.next he p.run L1 (by cases nz <;> decide) ?_, ?_, ⟨fwSame S1 (by decide) H.round, w1⟩, splIs_get (c := a.call rt S m0) q0 (by decide) (by decide) hat hm y0,
    splIs_get (c := a.call rt S m0) q1 (by decide) (by decide) hat hm y1, splIs_get (c := a.call rt S m0) q2 (by decide) (by decide) hat hm y2, hM⟩⟩
  · cases nz
    · exact .inr ⟨W.stop, by_contra fun hn ↦ Bool.noConfusion (hnz.mpr hn)⟩
    · exact .inl ⟨W.stop, hnz.mp rfl⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact W.kept (by simp [toHD])
  · exact (W.regs (.r14, nxR) (by simp [toHD])).trans enx

/-- **From `.L570` to the coefficients.** -/
theorem HeadCut.step (hinv : InvTablesSpec invStack) (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {st : MachineState}
    (H : HeadCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 6363)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 6702) ∧ a.claim.point.getD i 0 ≠ 0 ∨ st'.pc = Host.addrOf (k + 6546) ∧ a.claim.point.getD i 0 = 0) ∧
      MidCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st'.data) st :=
  (H.stepA hp he hpc).bind fun _ ⟨h1, p1, K1, A⟩ ↦ (A.stepB hinv hp he p1 K1 h1).bind fun _ ⟨h2, p2, K2, B⟩ ↦ (B.stepC hp he p2 K2 h2).bind fun _ ⟨h3, p3, K3, C⟩ ↦
    C.stepD hp he p3 K3 H.range H.model h3

/-- **Where the coordinate is not zero** the coefficients are the code's model's. -/
theorem MidCut.coef (H : MidCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ m) (h0 : a.claim.point.getD i 0 ≠ 0) :
    CoefCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ m := by
  refine ⟨H.pt, H.range, H.keep.held, H.keep.quad, ⟨H.keep.r12, H.keep.r13, H.r14, H.keep.r15⟩, H.round, fun j hj ↦ ?_, H.model⟩
  unfold coefsW
  rw [ite_eq_right h0]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · have := elem_of_split H.c0
    rw [← BitVec.add_zero (lf m0 1312)] at this
    exact this
  · have := elem_of_split H.c1
    rw [← lf_add m0 1312 24] at this
    exact this
  · have := elem_of_split H.c2
    rw [← lf_add m0 1312 48] at this
    exact this

end

#guard_axioms HeadCut.step
#guard_axioms MidCut.coef

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
