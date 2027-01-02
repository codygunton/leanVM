module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MatWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ImgRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstModel
import ProverAsm.Heavy

/-!
# The matrices of `RowMaps` in `prove_layer` (x86-64)

`MatAt t`: the loop's head (`4081`, or `4427` at its end) with the matrices of `t` input bytes at `5312`; `ImgAt.mats`: from the reduced images (`4054`) to the matrices of all `32`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (foldWords basisAt fieldOf)
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (bitVal)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

@[expose] public section

/-- The registers' masks. -/
def QRegs (m : MachineData) : Prop := ∀ p ∈ qR, ∀ j < 4, lane64 (m.zmms.get512 p.1) j = BitVec.ofNat 64 p.2

/-- **The matrices' loop** with `t` input bytes done. -/
structure MatAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C w wi rd : BitVec 64) (i t : Nat) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) sp pf pv σ i st
  held : MHeld a d m0 P B V C x st.data
  m : FW m0 st.data 800 (2 ^ (packLog a.steps - 4))
  ptr : FW m0 st.data 432 w.toNat
  words : ImgWords a m0 st.data
  segs : FW m0 st.data 456 2
  wide : FW m0 st.data 232 wi.toNat
  rax : reg st.data .rax = rd
  r8 : reg st.data .r8 = lf m0 11456
  r9 : reg st.data .r9 = BitVec.ofNat 64 t
  r14 : reg st.data .r14 = P.packW
  imgs : ∀ k < 3, ∀ n < 256, WordAt st.data.dmem (rd + BitVec.ofNat 64 (imO k n)) 8 (rdW x k n)
  masks : ∀ p ∈ qW, WordAt st.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 p.1) 8 p.2
  regs : QRegs st.data
  mats : ∀ t' < t, ∀ o < 24, FW m0 st.data (5312 + 192 * t' + 8 * o) (firstMats x t' o)

/-- The frame that the matrices' loop keeps besides. -/
abbrev maR : List (Nat × Nat) := mhR ++ [(800, 808), (432, 440), (288, 296), (848, 856), (456, 464)]

end

public section

theorem firstMats_eq (x : LayerState) (t o i : Nat) (hi : i < 64) :
    (firstMats x t o).testBit i = (rdW x ((8 * o + (7 - i / 8)) / 64) (8 * t + i % 8)).testBit ((8 * o + (7 - i / 8)) % 64) := by
  unfold firstMats rdW
  rw [matrixOf_bit, decide_eq_true hi, Bool.true_and, show (8 * o + (7 - i / 8)) / 64 * 256 + (16 * (t / 2) + 8 * (t % 2) + i % 8) = 256 * ((8 * o + (7 - i / 8)) / 64) + (8 * t + i % 8) by omega]

theorem firstMats_hi (x : LayerState) (t o i : Nat) (hi : 64 ≤ i) : (firstMats x t o).testBit i = false := by
  unfold firstMats
  rw [matrixOf_bit, decide_eq_false (by omega), Bool.false_and]

/-- A bit of a load. -/
theorem bitVal_load [Kraken.Labels] {env : Env} {r o v i : Nat} (h : (Sym.load r o 8).eval env = BitVec.ofNat 64 v) (hi : i < 64) : bitVal env (.load r o 8, i) = v.testBit i := by
  show ((Sym.load r o 8).eval env).getLsbD i = _
  rw [h, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
  simp [hi]

theorem qrm_got [Kraken.Labels] {env : Env} {Sf : SState} {m : MachineData} (h : qRM Sf = true) (hm : Match env Sf m) : QRegs m := fun p hp j hj ↦ by
  obtain ⟨_, q, e⟩ := laneIs_get (List.all_eq_true.mp (List.all_eq_true.mp h p hp) j (List.mem_range.mpr hj)) (by omega) hm
  rw [of_decide_eq_true q] at e
  exact e

theorem qregs_ok [Host] {env : Env} {m : MachineData} (h : QRegs m) (hz : ∀ r, ∀ j < 8, (Sym.vreg r j).eval env = lane64 (m.zmms.get512 r) j) :
    AllOf (fun p ↦ VecOk env p.2 (m.zmms.get512 p.1)) (qR.map fun p ↦ lnR p.1 (List.replicate 4 (.lit p.2))) := allOf_of fun q hq ↦ by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact vecOk_ln (hz p.1) fun j hj ↦ by
    rw [List.getElem_replicate]
    exact (h p hp j (by simpa using hj)).trans rfl

/-- A frame's word as a walk's start wants it, by its place. -/
theorem lbytes [Kraken.Labels] {c : LCall} {m : MachineData} {fx : List Fx} {w r : List Region} {ret : BitVec 64} {o v : Nat} (h : WordAt m.dmem (c.l + BitVec.ofNat 64 o) 8 v) :
    ∀ i < 8, m.dmem.get? ((sE m c fx w r ret).base 0 + BitVec.ofNat 64 (o + i)) = some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 v) i) := fun i hi ↦ by
  have := WordAt.byte h hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  refine this.trans ?_
  rw [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 h), Nat.pow_mul]

/-- The frame's words off what a stretch writes, by their places. -/
theorem Eff.fword [Kraken.Labels] {c : LCall} {K : List Region} {W : List (Nat × Nat)} {d1 d2 : DataMem} (E : Eff c K W d1 d2) {o v : Nat} (h1 : o + 8 ≤ 74480) (h2 : ∀ ab ∈ W, o + 8 ≤ ab.1 ∨ ab.2 ≤ o)
    (h : WordAt d1 (c.l + BitVec.ofNat 64 o) 8 v) : WordAt d2 (c.l + BitVec.ofNat 64 o) 8 v := h.of_agree fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact E _ (.inl ⟨o + i, by omega, fun ab hab hin ↦ by have := h2 ab hab; omega, rfl⟩)

variable [Host] {k : Nat} {rt : Runtime} {S Si : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr}
  {st s0 : MachineState} {M : MachineState → Prop} {B V C w wi rd : BitVec 64}

/-- **The masks** (`4054` to `4081`). -/
theorem ImgAt.head (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (H : ImgAt k rt S a d m0 lines P x sp pf pv B V C w wi rd st)
    (cont : ∀ st', MatAt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4081 0 st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  refine walkO hp he A 0 (fx := ctFx qaC) [] [] (nw := 0) qaRun (by heavy_decide) rfl nil_ob nil_ob .nil nil_ob trivial trivial trivial
    (ctW_ok he A.run qa_ok fun i hi ↦ by have := ct_base (m := st.data) (c := a.call rt S m0) (cs := qaC) (fx := []) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) i hi; rwa [List.append_nil] at this) (alF_ok he (by decide)) fun T hT s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E1 := E1 ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) fun _ h ↦ ⟨.inl h, nil_ob⟩
  obtain ⟨S1, hm1, hmore⟩ := W1.raw
  have sub : ∀ b ∈ mBl a P B V C, b ∈ (rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have kp : ∀ {o v : Nat}, offR [(o, o + 8)] ((0, 16) :: toQA.fr) = true → FW m0 st.data o v → FW m0 s1.data o v := fun ho h ↦ fwSame (E1.fr ho) (by simp [inR]) h
  refine cont s1 ⟨⟨_, b1, W1.stop⟩, H.held.eff E1 (by decide) sub, kp (by decide) H.m, kp (by decide) H.ptr, ⟨kp (by decide) H.words.live, kp (by decide) H.words.top⟩, kp (by decide) H.segs, ?_,
    (W1.regs (.rax, .reg .rax) (by simp [toQA])).trans H.rax, (W1.regs (.r8, .reg .r8) (by simp [toQA])).trans H.r8, W1.regs (.r9, .lit 0) (by simp [toQA]), (W1.regs (.r14, .reg .r14) (by simp [toQA])).trans H.r14,
    fun t ht n hn ↦ E1.word (b := (rd, 6144)) (List.mem_cons_self ..) (show imO t n + 8 ≤ 6144 by unfold imO; omega) (H.imgs t ht n hn), fun p hp ↦ ?_, qrm_got hmore hm1, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  · have := W1.fw (o := 248) (v := .reg .r15) (List.mem_cons_self ..) H.r15
    rwa [← lf_eq] at this
  · have : WordAt s1.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 p.1) 8 (BitVec.ofNat 64 p.2).toNat := W1.fw (o := p.1) (v := .lit p.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) (rfl : (Sym.lit p.2).eval _ = BitVec.ofNat 64 p.2)
    have hl : ∀ p ∈ qW, p.2 < 2 ^ 64 := by decide
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl p hp)] at this

/-- **An input byte.** -/
theorem MatAt.turn (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {t : Nat} (H : MatAt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4081 t st) (ht : t < 32)
    (cont : ∀ st', MatAt k rt S a d m0 lines P x sp pf pv B V C w wi rd (if t = 31 then 4427 else 4081) (t + 1) st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have r8e : ∀ {m : MachineData} {fx : List Fx} {w r : List Region} {ret : BitVec 64}, (Sym.ptr 0 11472).eval (sE m (a.call rt S m0) fx w r ret) = lf m0 11456 := by
    intro m fx w r ret
    rw [show lf m0 11456 = (a.call rt S m0).l + BitVec.ofNat 64 11472 from lf_eq (a.call rt S m0) 11456]
    exact ev_ptr0 (c := a.call rt S m0) 11472
  have sub : ∀ b ∈ mBl a P B V C, b ∈ (rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  refine walkO hp he A 0 (fx := ctFx qbC) [] [⟨(rd, 6144), 64 * t, 4160⟩] (nw := 0) qbRun (by heavy_decide) rfl nil_ob
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl (List.mem_cons_self ..), (show 0 < 4160 by decide), (show 64 * t + 4160 ≤ 6144 by omega)⟩) .nil nil_ob ⟨H.r8.trans r8e.symm, trivial⟩ ⟨?_, trivial⟩
    (qregs_ok H.regs fun _ _ _ ↦ rfl)
    (allOf_append (ctW_ok he A.run qb_ok fun i hi ↦ by have := ct_base (m := st.data) (c := a.call rt S m0) (cs := qbC) (fx := []) (w := []) (r := [(⟨(rd, 6144), 64 * t, 4160⟩ : Ob).reg]) (ret := (Host.addrOf (k + 0)).toBitVec) i hi; rwa [List.append_nil] at this)
      (allOf_of fun w' hw' ↦ by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw'; exact lbytes (H.masks p hp)))
    (allOf_append (alF_ok he (by decide)) ⟨(by
        have := ctA_ok (m := st.data) (w := []) (r := [(⟨(rd, 6144), 64 * t, 4160⟩ : Ob).reg]) (ret := (Host.addrOf (k + 0)).toBitVec) he (cs := qbC) (fx := []) 0 (n := 32) (k := 5) (l := ".LCPI228_0") (bs := b8 0 ++ b8 1 ++ b8 2 ++ b8 3) rfl (by decide +kernel) rfl (by decide)
        rwa [List.append_nil] at this), trivial⟩) fun T hT s1 W1 b1 E1 ↦ ?_
  · refine al_ok (b := rd + BitVec.ofNat 64 (64 * t)) (n := 4160) rfl ?_
    rw [ev_add, show (Sym.reg .rax).eval _ = reg st.data .rax from rfl, H.rax]
    congr 1
    show BinOp.apply .shl .W64 (reg st.data .r9) (BitVec.ofNat 64 6) = _
    rw [H.r9]
    have : ∀ t < 32, BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * t) := by decide
    exact this t ht
  obtain rfl := List.mem_singleton.mp hT
  have E1 := E1 ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) fun _ h ↦ ⟨.inl h, nil_ob⟩
  obtain ⟨S1, hm1, hmore⟩ := W1.raw
  simp only [toQB, Bool.and_eq_true] at hmore
  have hq1 := qrm_got hmore.1 hm1
  have A1 : AtL k (a.call rt S m0) lines ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) sp pf pv σ 4405 s1 := ⟨b1, W1.stop⟩
  have mt : ∀ o < 24, WordAt s1.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (11472 + 8 * o)) 8 (firstMats x t o) := fun o ho ↦ by
    refine bitsAt_word hm1 (List.all_eq_true.mp hmore.2 o (List.mem_range.mpr ho)) (b := ((a.call rt S m0).l, 74480)) rfl (show 11472 + 8 * o + 8 ≤ 74480 by omega) (fun i hi ↦ ?_) fun i hi ↦ firstMats_hi x t o i hi
    rw [firstMats_eq x t o i hi]
    have hw := H.imgs ((8 * o + (7 - i / 8)) / 64) (by omega) (8 * t + i % 8) (by omega)
    refine bitVal_load (ProverX64V3Clmul.Trace.eval_load (r := 9) ?_) (Nat.mod_lt _ (by decide))
    rw [Env.base_eq (b := rd + BitVec.ofNat 64 (64 * t)) (n := 4160) rfl, BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * t + (2048 * ((8 * o + (7 - i / 8)) / 64) + 8 * (i % 8)) = imO ((8 * o + (7 - i / 8)) / 64) (8 * t + i % 8) by unfold imO; omega]
    exact hw
  have r91 : reg s1.data .r9 = BitVec.ofNat 64 t := (W1.regs (.r9, .reg .r9) (by simp [toQB])).trans H.r9
  refine walkO hp he A1 0 (fx := []) [] [] (nw := 0) (Ts := [toQC t]) (qcRun ht) ?_ rfl nil_ob nil_ob .nil nil_ob ⟨r91, trivial⟩ trivial (qregs_ok hq1 fun _ _ _ ↦ rfl) trivial (alF_ok he (by decide)) fun T hT s2 W2 b2 E2 ↦ ?_
  · have : ∀ t < 32, [toQC t].all (toOk 0 0 0) = true := by decide
    rw [Bool.and_eq_true]
    exact ⟨rfl, this t ht⟩
  obtain rfl := List.mem_singleton.mp hT
  have E2 := E2 ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) fun _ h ↦ ⟨.inl h, nil_ob⟩
  obtain ⟨S2, hm2, hmore2⟩ := W2.raw
  have hmR : ∀ t < 32, offR maR ((0, 16) :: (toQC t).fr) = true := by decide
  have sf : ∀ {R : List (Nat × Nat)}, offR maR ((0, 16) :: (toQC t).fr) = true → (∀ ab ∈ R, ab ∈ maR) → offR R ((0, 16) :: (toQC t).fr) = true := fun h1 h2 ↦ List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp h1 ab (h2 ab hab)
  have k1 : ∀ {o v : Nat}, offR [(o, o + 8)] ((0, 16) :: toQB.fr) = true → (o, o + 8) ∈ maR → FW m0 st.data o v → FW m0 s2.data o v := fun ho hm h ↦
    fwSame (E2.fr (R := [(_, _)]) (sf (hmR t ht) fun _ h ↦ List.mem_singleton.mp h ▸ hm)) (by simp [inR]) (fwSame (E1.fr ho) (by simp [inR]) h)
  have hqW : ∀ t < 32, ∀ p ∈ qW, p.1 + 8 ≤ 74480 ∧ (∀ ab ∈ (0, 16) :: toQB.fr, p.1 + 8 ≤ ab.1 ∨ ab.2 ≤ p.1) ∧ ∀ ab ∈ (0, 16) :: (toQC t).fr, p.1 + 8 ≤ ab.1 ∨ ab.2 ≤ p.1 := by decide
  have h232 : ∀ t < 32, offR [(232, 240)] ((0, 16) :: (toQC t).fr) = true := by decide
  refine cont s2 ⟨⟨_, b2, W2.stop⟩, (H.held.eff E1 (by decide) sub).eff E2 (sf (hmR t ht) fun _ h ↦ List.mem_append_left _ h) sub, k1 (by decide) (by simp) H.m, k1 (by decide) (by simp) H.ptr, ⟨k1 (by decide) (by simp) H.words.live, k1 (by decide) (by simp) H.words.top⟩,
    k1 (by decide) (by simp) H.segs, fwSame (E2.fr (h232 t ht)) (by decide) (fwSame (E1.fr (R := [(232, 240)]) (by decide)) (by decide) H.wide), (W2.regs (.rax, .reg .rax) (by simp [toQC])).trans ((W1.regs (.rax, .reg .rax) (by simp [toQB])).trans H.rax),
    (W2.regs (.r8, .reg .r8) (by simp [toQC])).trans ((W1.regs (.r8, .ptr 0 11472) (by simp [toQB])).trans r8e), W2.regs (.r9, .lit (t + 1)) (by simp [toQC]), (W2.regs (.r14, .reg .r14) (by simp [toQC])).trans ((W1.regs (.r14, .reg .r14) (by simp [toQB])).trans H.r14),
    fun j hj n hn ↦ E2.word (b := (rd, 6144)) (List.mem_cons_self ..) (show imO j n + 8 ≤ 6144 by unfold imO; omega) (E1.word (b := (rd, 6144)) (List.mem_cons_self ..) (show imO j n + 8 ≤ 6144 by unfold imO; omega) (H.imgs j hj n hn)),
    fun p hp ↦ ?_, qrm_got hmore2 hm2, fun t' ht' o ho ↦ ?_⟩
  · obtain ⟨g1, g2, g3⟩ := hqW t ht p hp
    exact E2.fword g1 g3 (E1.fword g1 g2 (H.masks p hp))
  · show WordAt s2.data.dmem (lf m0 (5312 + 192 * t' + 8 * o)) 8 _
    rw [show lf m0 (5312 + 192 * t' + 8 * o) = (a.call rt S m0).l + BitVec.ofNat 64 (5312 + 192 * t' + 8 * o + 16) from lf_eq (a.call rt S m0) _, show 5312 + 192 * t' + 8 * o + 16 = 5328 + 192 * t' + 8 * o by omega]
    by_cases h : t' = t
    · subst h
      have hlt : firstMats x t' o < 2 ^ 64 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (mt o ho)
      have := W2.fw (o := 5328 + 192 * t' + 8 * o) (v := fL (11456 + 8 * o)) (List.mem_map.mpr ⟨o, List.mem_range.mpr ho, rfl⟩) (ProverX64V3Clmul.Trace.eval_load (r := 0) (off := 11456 + 8 * o + 16) (v := firstMats x t' o) (by
        rw [Env.base_eq (b := (a.call rt S m0).l) (n := 74480) rfl, show 11456 + 8 * o + 16 = 11472 + 8 * o by omega]; exact mt o ho))
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    · have h1 := H.mats t' (by omega) o ho
      have h1 : WordAt st.data.dmem (lf m0 (5312 + 192 * t' + 8 * o)) 8 _ := h1
      rw [show lf m0 (5312 + 192 * t' + 8 * o) = (a.call rt S m0).l + BitVec.ofNat 64 (5312 + 192 * t' + 8 * o + 16) from lf_eq (a.call rt S m0) _, show 5312 + 192 * t' + 8 * o + 16 = 5328 + 192 * t' + 8 * o by omega] at h1
      refine E2.fword (by omega) (fun ab hab ↦ ?_) (E1.fword (by omega) (fun ab hab ↦ ?_) h1)
      · simp only [toQC, List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl | rfl <;> simp only <;> omega
      · simp only [toQB, List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- **All input bytes** (`4054` to `4427`). -/
theorem ImgAt.mats (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (H : ImgAt k rt S a d m0 lines P x sp pf pv B V C w wi rd st)
    (cont : ∀ st', MatAt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4427 32 st' → Goes k s0 M st') : Goes k s0 M st := by
  refine H.head hp he fun s1 H1 ↦ ?_
  have key : ∀ {n t : Nat} {st : MachineState}, t + n = 32 → 0 < n → MatAt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4081 t st → Goes k s0 M st := by
    intro n
    induction n with
    | zero => exact fun _ h ↦ absurd h (Nat.lt_irrefl 0)
    | succ n ih =>
      intro t st htn _ H
      refine H.turn hp he (by omega) fun st' H' ↦ ?_
      by_cases h : t = 31
      · subst h; exact cont st' H'
      · rw [ite_eq_right h] at H'
        exact ih (by omega) (by omega) H'
  exact key (n := 32) (by decide) (by decide) H1

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ImgAt.mats
