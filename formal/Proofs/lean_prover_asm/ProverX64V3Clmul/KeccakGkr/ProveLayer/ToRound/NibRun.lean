module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NibWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MatRun
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.MapRun
import ProverAsm.Heavy

/-!
# The nibbles' tables of `RowMaps` in `prove_layer` (x86-64)

- `NibIn`: what a turn keeps; `NibAt t`: the loop's head (`4439`, or `4593` at its end) with the tables of `t` input bytes at `11456`; `NibAt.turn`;
- `MapsAt`: `RowMaps` at `49856`, the images freed (`4604`); `MatAt.maps`: from the matrices (`4427`) to it.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

@[expose] public section

/-- The registers' words. -/
def RRegs (l : List (RegMm × List Nat)) (m : MachineData) : Prop := ∀ p ∈ l, ∀ j < 4, lane64 (m.zmms.get512 p.1) j = BitVec.ofNat 64 (p.2.getD j 0)

/-- **The tables of the first `n` matrices**, `32` bytes each, from the frame's byte `b`: matrix `24 t + o` is the one of input byte `t` and output byte `o`. -/
def TabsTo (x : LayerState) (c : LCall) (b : Nat) (t0 n : Nat) (m : MachineData) : Prop :=
  ∀ r < n, ∀ i < 32, m.dmem.get? (c.l + BitVec.ofNat 64 (b + 32 * r + i)) = some (UInt8.ofNat (nibbleTable (firstMats x (t0 + r / 24) (r % 24)) i))

/-- **What the loop keeps.** -/
structure NibIn [Kraken.Labels] (a : LayerArgs) (d : Nat) (m0 : MachineData) (P : Ptrs2) (B V C : BitVec 64) (x : LayerState) (w wi rd : BitVec 64) (md : MachineData) : Prop where
  held : MHeld a d m0 P B V C x md
  m : FW m0 md 800 (2 ^ (packLog a.steps - 4))
  ptr : FW m0 md 432 w.toNat
  words : ImgWords a m0 md
  segs : FW m0 md 456 2
  wide : FW m0 md 232 wi.toNat
  red : FW m0 md 64 rd.toNat
  low : ∀ j < 4, FW m0 md (32 + 8 * j) ([0x0706050403020100, 0x0f0e0d0c0b0a0908, 0, 0].getD j 0)
  mats : ∀ t < 32, ∀ o < 24, FW m0 md (5312 + 192 * t + 8 * o) (firstMats x t o)

/-- The frame's ranges of `NibIn`. -/
abbrev nkR : List (Nat × Nat) := maR ++ [(232, 240), (64, 72), (32, 64), (5312, 11456)]

/-- **The loop's head** with the tables of `t` input bytes. -/
structure NibAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C w wi rd : BitVec 64) (i t : Nat) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) sp pf pv σ i st
  kept : NibIn a d m0 P B V C x w wi rd st.data
  r12 : reg st.data .r12 = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = (a.call rt S m0).l + BitVec.ofNat 64 (5328 + 192 * t)
  regs : RRegs rR st.data
  tabs : TabsTo x (a.call rt S m0) 11472 0 (24 * t) st.data

/-- **The matrices' loop** of turn `t`: the tables of `j` matrices are at `49856`. -/
structure NibIt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C w wi rd : BitVec 64) (i t j : Nat) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) sp pf pv σ i st
  kept : NibIn a d m0 P B V C x w wi rd st.data
  r12 : reg st.data .r12 = BitVec.ofNat 64 t
  r13 : reg st.data .r13 = (a.call rt S m0).l + BitVec.ofNat 64 (5328 + 192 * t)
  rax : reg st.data .rax = BitVec.ofNat 64 (8 * j)
  regs : RRegs rR8 st.data
  tabs : TabsTo x (a.call rt S m0) 11472 0 (24 * t) st.data
  mats : ∀ o < 24, FW m0 st.data (2432 + 8 * o) (firstMats x t o)
  new : TabsTo x (a.call rt S m0) 49872 t j st.data

/-- **`RowMaps` is made** (`4604`): its tables are at `49856`, and R12 has their address. -/
structure MapsAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C w : BitVec 64) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((w, 384) :: mBl a P B V C) sp pf pv σ 4604 st
  held : MHeld a d m0 P B V C x st.data
  m : FW m0 st.data 800 (2 ^ (packLog a.steps - 4))
  ptr : FW m0 st.data 432 w.toNat
  words : ImgWords a m0 st.data
  segs : FW m0 st.data 456 2
  r12 : reg st.data .r12 = lf m0 49856
  tabs : ∀ t < 32, ∀ o < 24, ∀ i < 32, WordAt st.data.dmem (lf m0 49856 + BitVec.ofNat 64 (768 * t + 32 * o + i)) 1 (nibbleTable (firstMats x t o) i)

end

public section

theorem rrm_got [Kraken.Labels] {env : Env} {Sf : SState} {m : MachineData} {l : List (RegMm × List Nat)} (h : rRM l Sf = true) (hm : Match env Sf m) : RRegs l m := fun p hp j hj ↦ by
  obtain ⟨_, q, e⟩ := laneIs_get (List.all_eq_true.mp (List.all_eq_true.mp h p hp) j (List.mem_range.mpr hj)) (by omega) hm
  rw [of_decide_eq_true q] at e
  exact e

theorem rregs_ok [Host] {env : Env} {m : MachineData} {l : List (RegMm × List Nat)} (h : RRegs l m) (h4 : ∀ p ∈ l, p.2.length = 4) (hz : ∀ r, ∀ j < 8, (Sym.vreg r j).eval env = lane64 (m.zmms.get512 r) j) :
    AllOf (fun p ↦ VecOk env p.2 (m.zmms.get512 p.1)) (rRV l) := allOf_of fun q hq ↦ by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact vecOk_ln (hz p.1) fun j hj ↦ by
    have hj : j < p.2.length := by simpa using hj
    rw [List.getElem_map, h p hp j (by have := h4 p hp; omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl

theorem rR_len : (∀ p ∈ rR, p.2.length = 4) ∧ ∀ p ∈ rR8, p.2.length = 4 := by decide

theorem RRegs.sub {l l' : List (RegMm × List Nat)} {m : MachineData} (h : RRegs l m) (hs : ∀ p ∈ l', p ∈ l) : RRegs l' m := fun p hp ↦ h p (hs p hp)

theorem Eff.fbyte [Kraken.Labels] {c : LCall} {K : List Region} {W : List (Nat × Nat)} {d1 d2 : DataMem} (E : Eff c K W d1 d2) {o : Nat} (h1 : o < 74480) (h2 : OffR W o) : d2.get? (c.l + BitVec.ofNat 64 o) = d1.get? (c.l + BitVec.ofNat 64 o) :=
  E _ (.inl ⟨o, h1, h2, rfl⟩)

theorem TabsTo.eff [Kraken.Labels] {c : LCall} {x : LayerState} {b t0 n : Nat} {m m' : MachineData} {K : List Region} {W : List (Nat × Nat)} (H : TabsTo x c b t0 n m) (E : Eff c K W m.dmem m'.dmem) (hb : b + 32 * n ≤ 74480)
    (hW : ∀ u < 32 * n, OffR W (b + u)) : TabsTo x c b t0 n m' := fun r hr i hi ↦ by
  rw [Nat.add_assoc]
  refine (E.fbyte (by omega) (hW _ (by omega))).trans ?_
  rw [← Nat.add_assoc]
  exact H r hr i hi

theorem NibIn.eff [Kraken.Labels] {a : LayerArgs} {d : Nat} {m0 m m' : MachineData} {P : Ptrs2} {B V C : BitVec 64} {x : LayerState} {w wi rd : BitVec 64} {rt : Runtime} {S : Nat} {K : List Region} {W : List (Nat × Nat)}
    (H : NibIn a d m0 P B V C x w wi rd m) (E : Eff (a.call rt S m0) K W m.dmem m'.dmem) (hW : offR nkR W = true) (hK : ∀ b ∈ mBl a P B V C, b ∈ K) : NibIn a d m0 P B V C x w wi rd m' := by
  have hd := E.fr hW
  have sf : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ nkR) → offR R W = true := fun h2 ↦ List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (h2 ab hab)
  have t : ∀ {o v : Nat}, inR nkR o 8 = true → FW m0 m o v → FW m0 m' o v := fun h1 h2 ↦ fwSame hd h1 h2
  have hm : ∀ t < 32, ∀ o < 24, inR nkR (5312 + 192 * t + 8 * o) 8 = true := by decide +kernel
  have hl : ∀ j < 4, inR nkR (32 + 8 * j) 8 = true := by decide
  exact ⟨H.held.eff E (sf fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)) hK, t (by decide) H.m, t (by decide) H.ptr, ⟨t (by decide) H.words.live, t (by decide) H.words.top⟩, t (by decide) H.segs, t (by decide) H.wide, t (by decide) H.red,
    fun j hj ↦ t (hl j hj) (H.low j hj), fun t' ht o ho ↦ t (hm t' ht o ho) (H.mats t' ht o ho)⟩

theorem ra_ok : ctOk raC = true := by heavy_decide
theorem rb_ok : ctOk [(".LCPI228_39", [15])] = true := by heavy_decide
theorem rd_ok : ctOk rdC = true := by heavy_decide

/-- Bytes of a word. -/
theorem byte_of_bits {y : BitVec 64} {i : Nat} {n : Nat} (h : ∀ b < 8, y.getLsbD (8 * i + b) = n.testBit b) : NativeRustcX64.Sym.byteOf y i = UInt8.ofNat n := by
  apply UInt8.toNat.inj
  rw [NativeRustcX64.Sym.byteOf, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro b
  rw [show (2 : Nat) ^ 8 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
  by_cases hb : b < 8
  · rw [Nat.add_comm, h b hb]
  · simp [hb]

variable [Host] {k : Nat} {rt : Runtime} {S Si : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr}
  {st s0 : MachineState} {M : MachineState → Prop} {B V C w wi rd : BitVec 64}

omit [Host] in
theorem mBl3 : ∀ b ∈ mBl a P B V C, b ∈ (rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

/-- **The loop's masks** (`4427` to `4439`). -/
theorem MatAt.nibs (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (H : MatAt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4427 32 st)
    (cont : ∀ st', NibAt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4439 0 st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have hal : ∀ i l bs, raC[i]? = some (l, bs) → (l, 32) ∈ ProverAsm.Contract.Prove.EntryImage.proveImageAll.aligns → ((alignFact (1 + i) 32).1.eval (oE st.data (a.call rt S m0) (ctFx raC) [] [] (k + 0))).toNat < (alignFact (1 + i) 32).2 := fun i l bs h1 h2 ↦ by
    have := ctA_ok (m := st.data) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) he (cs := raC) (fx := []) i (n := 32) (k := 5) h1 h2 rfl (by decide)
    rwa [List.append_nil] at this
  refine walkO hp he A 0 (fx := ctFx raC) [] [] (nw := 0) raRun (by heavy_decide) rfl nil_ob nil_ob .nil nil_ob trivial trivial trivial
    (ctW_ok he A.run ra_ok fun i hi ↦ by have := ct_base (m := st.data) (c := a.call rt S m0) (cs := raC) (fx := []) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) i hi; rwa [List.append_nil] at this)
    (allOf_append (alF_ok he (by decide)) ⟨hal 0 _ _ rfl (by decide +kernel), hal 1 _ _ rfl (by decide +kernel), trivial⟩) fun T hT s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E1 := E1 ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) fun _ h ↦ ⟨.inl h, nil_ob⟩
  obtain ⟨S1, hm1, hmore⟩ := W1.raw
  have hmt : ∀ t < 32, ∀ o < 24, offR [(5312 + 192 * t + 8 * o, 5312 + 192 * t + 8 * o + 8)] ((0, 16) :: toRA.fr) = true := by decide +kernel
  have kp : ∀ {o v : Nat}, offR [(o, o + 8)] ((0, 16) :: toRA.fr) = true → FW m0 st.data o v → FW m0 s1.data o v := fun ho h ↦ fwSame (E1.fr ho) (by simp [inR]) h
  refine cont s1 ⟨⟨_, b1, W1.stop⟩, ⟨H.held.eff E1 (by decide) mBl3, kp (by decide) H.m, kp (by decide) H.ptr, ⟨kp (by decide) H.words.live, kp (by decide) H.words.top⟩, kp (by decide) H.segs, kp (by decide) H.wide, ?_, fun j hj ↦ ?_,
    fun t ht o ho ↦ kp (hmt t ht o ho) (H.mats t ht o ho)⟩, W1.regs (.r12, .lit 0) (by simp [toRA]), (W1.regs (.r13, .ptr 0 5328) (by simp [toRA])).trans (ev_ptr0 (c := a.call rt S m0) 5328), rrm_got hmore hm1, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  · have := W1.fw (o := 80) (v := .reg .rax) (List.mem_cons_self ..) H.rax
    rwa [← lf_eq] at this
  · have : WordAt s1.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (48 + 8 * j)) 8 (BitVec.ofNat 64 ([0x0706050403020100, 0x0f0e0d0c0b0a0908, 0, 0].getD j 0)).toNat := W1.fw (o := 48 + 8 * j) (v := .lit ([0x0706050403020100, 0x0f0e0d0c0b0a0908, 0, 0].getD j 0)) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)) (rfl : (Sym.lit ([0x0706050403020100, 0x0f0e0d0c0b0a0908, 0, 0].getD j 0)).eval _ = BitVec.ofNat 64 ([0x0706050403020100, 0x0f0e0d0c0b0a0908, 0, 0].getD j 0))
    have hl : ∀ j < 4, ([0x0706050403020100, 0x0f0e0d0c0b0a0908, 0, 0] : List Nat).getD j 0 < 2 ^ 64 := by decide
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl j hj)] at this
    show WordAt s1.data.dmem (lf m0 (32 + 8 * j)) 8 _
    rw [show lf m0 (32 + 8 * j) = (a.call rt S m0).l + BitVec.ofNat 64 (32 + 8 * j + 16) from lf_eq (a.call rt S m0) _, show 32 + 8 * j + 16 = 48 + 8 * j by omega]
    exact this

/-- **A matrix**: its `32` images. -/
theorem NibIt.turn (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {t j : Nat} (ht : t < 32) (hj : j < 24) (H : NibIt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4455 t j st)
    (cont : ∀ st', NibIt k rt S a d m0 lines P x sp pf pv B V C w wi rd (if j = 23 then 4568 else 4455) t (j + 1) st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  refine walkO hp he A 0 (fx := []) [] [] (nw := 0) (Ts := [toRC j]) (ranOk_get (List.all_eq_true.mp rcAll j (List.mem_range.mpr hj))) (by rfl) rfl nil_ob nil_ob .nil nil_ob ⟨H.rax, trivial⟩ trivial
    (rregs_ok H.regs rR_len.2 fun _ _ _ ↦ rfl) trivial trivial fun T hT s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E1 : Eff (a.call rt S m0) ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] st.data.dmem s1.data.dmem := E1 _ fun _ h ↦ ⟨.inl h, nil_ob⟩
  obtain ⟨S1, hm1, hmore1⟩ := W1.raw
  have A1 : AtL k (a.call rt S m0) lines ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) sp pf pv σ 4457 s1 := ⟨b1, W1.stop⟩
  have q1 := rrm_got (l := rR8) hmore1 hm1
  have hlt : firstMats x t j < 2 ^ 64 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (H.mats j hj)
  have rsi1 : reg s1.data .rsi = BitVec.ofNat 64 (firstMats x t j) := (W1.regs (.rsi, fL (2432 + 8 * j)) (by simp [toRC])).trans (fe' (c := a.call rt S m0) (H.mats j hj))
  refine walkA hp he A1 0 (fx := ctFx rdC) rdRun (by heavy_decide) trivial (rregs_ok q1 rR_len.2 fun _ _ _ ↦ rfl)
    (ctW_ok he A1.run rd_ok fun i hi ↦ by have := ct_base (m := s1.data) (c := a.call rt S m0) (cs := rdC) (fx := []) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) i hi; rwa [List.append_nil] at this) trivial fun T hT s2 W2 b2 E2 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E2 : Eff (a.call rt S m0) ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s1.data.dmem s2.data.dmem := E2 _ fun _ h ↦ .inl h
  obtain ⟨S2, hm2, hmore2⟩ := W2.raw
  simp only [toRD, Bool.and_eq_true] at hmore2
  have q2 := rrm_got (l := rR8) hmore2.1 hm2
  have A2 : AtL k (a.call rt S m0) lines ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) sp pf pv σ 4564 s2 := ⟨b2, W2.stop⟩
  have hv : ∀ l < 4, ∀ i < 8, NativeRustcX64.Sym.byteOf (lane64 (s2.data.zmms.get512 .mm0) l) i = UInt8.ofNat (nibbleTable (firstMats x t j) (8 * l + i)) := fun l hl i hi ↦ by
    obtain ⟨v, p, e⟩ := laneIs_get (List.all_eq_true.mp hmore2.2 l (List.mem_range.mpr hl)) (by omega) hm2
    rw [e]
    refine byte_of_bits fun b hb ↦ ?_
    have := netOk_val (env := oE s1.data (a.call rt S m0) (ctFx rdC) [] [] (k + 0)) hl p (i := 8 * i + b) (by omega)
    rw [this, show (oE s1.data (a.call rt S m0) (ctFx rdC) [] [] (k + 0)).regs .rsi = BitVec.ofNat 64 (firstMats x t j) from rsi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (8 * i + b) / 8 = i by omega, show (8 * i + b) % 8 = b by omega]
  have rg2 : ∀ r ∈ [Reg64.rax, .r12, .r13], reg s2.data r = reg s1.data r := fun r hr ↦ W2.regs (r, .reg r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have rax2 : reg s2.data .rax = BitVec.ofNat 64 (8 * j) := (rg2 _ (by simp)).trans (W1.regs (.rax, .lit (8 * j)) (by simp [toRC]))
  have hTe : ∀ j < 24, [toRE j].all (toOk 0 0 0) = true := by decide
  refine walkO hp he A2 0 (fx := []) [] [] (nw := 0) (Ts := [toRE j]) (ranOk_get (List.all_eq_true.mp reAll j (List.mem_range.mpr hj))) (by rw [Bool.and_eq_true]; exact ⟨rfl, hTe j hj⟩) rfl nil_ob nil_ob .nil nil_ob ⟨rax2, trivial⟩ trivial
    (rregs_ok q2 rR_len.2 fun _ _ _ ↦ rfl) trivial trivial fun T hT s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E3 : Eff (a.call rt S m0) ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16), (49872 + 32 * j, 49872 + 32 * j + 32)] s2.data.dmem s3.data.dmem := E3 _ fun _ h ↦ ⟨.inl h, nil_ob⟩
  obtain ⟨S3, hm3, hmore3⟩ := W3.raw
  have hN : ∀ j < 24, offR (nkR ++ [(2432, 2624)]) [(0, 16), (49872 + 32 * j, 49872 + 32 * j + 32)] = true := by decide
  have sf : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ nkR ++ [(2432, 2624)]) → offR R [(0, 16), (49872 + 32 * j, 49872 + 32 * j + 32)] = true := fun h2 ↦ List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp (hN j hj) ab (h2 ab hab)
  have E12 := E1.trans E2
  have hR : ∀ o < 24, inR [(2432, 2624)] (2432 + 8 * o) 8 = true := by decide
  refine cont s3 ⟨⟨_, b3, W3.stop⟩, (H.kept.eff E12 (by decide) mBl3).eff E3 (sf fun _ h ↦ List.mem_append_left _ h) mBl3, ?_, ?_, W3.regs (.rax, .lit (8 * (j + 1))) (by simp [toRE]), rrm_got (l := rR8) hmore3 hm3,
    (H.tabs.eff E12 (by omega) fun u hu ab hab ↦ ?_).eff E3 (by omega) fun u hu ab hab ↦ ?_, fun o ho ↦ fwSame (E3.fr (R := [(2432, 2624)]) (sf fun _ h ↦ List.mem_append_right _ h)) (hR o ho) (fwSame (E12.fr (R := [(2432, 2624)]) (by decide)) (hR o ho) (H.mats o ho)), fun r hr i hi ↦ ?_⟩
  · exact (W3.regs (.r12, .reg .r12) (by simp [toRE])).trans ((rg2 _ (by simp)).trans ((W1.regs (.r12, .reg .r12) (by simp [toRC])).trans H.r12))
  · exact (W3.regs (.r13, .reg .r13) (by simp [toRE])).trans ((rg2 _ (by simp)).trans ((W1.regs (.r13, .reg .r13) (by simp [toRC])).trans H.r13))
  · obtain rfl := List.mem_singleton.mp hab; simp only; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl <;> simp only <;> omega
  · by_cases h : r = j
    · subst h
      rw [show r / 24 = 0 by omega, show r % 24 = r by omega, Nat.add_zero, show 49872 + 32 * r + i = 49872 + 32 * r + 8 * (i / 8) + i % 8 by omega]
      have hw := WordAt.byte (W3.fw (o := 49872 + 32 * r + 8 * (i / 8)) (v := .vreg .mm0 (i / 8)) (List.mem_map.mpr ⟨i / 8, List.mem_range.mpr (by omega), rfl⟩) rfl) (i := i % 8) (Nat.mod_lt _ (by decide))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
      refine hw.trans ?_
      have := hv (i / 8) (by omega) (i % 8) (Nat.mod_lt _ (by decide))
      rw [NativeRustcX64.Sym.byteOf, Nat.pow_mul, show 8 * (i / 8) + i % 8 = i by omega] at this
      exact congrArg some this
    · refine (E3.fbyte (by omega) fun ab hab ↦ ?_).trans ((E12.fbyte (by omega) fun ab hab ↦ ?_).trans (H.new r (by omega) i hi))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl <;> simp only <;> omega
      · obtain rfl := List.mem_singleton.mp hab; simp only; omega

/-- **An input byte.** -/
theorem NibAt.turn (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) {t : Nat} (ht : t < 32) (H : NibAt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4439 t st)
    (cont : ∀ st', NibAt k rt S a d m0 lines P x sp pf pv B V C w wi rd (if t = 31 then 4593 else 4439) (t + 1) st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have hpt : ∀ {m : MachineData} {fx : List Fx} {w r : List Region} {ret : BitVec 64} (n : Nat), (Sym.ptr 0 (n : Int)).eval (sE m (a.call rt S m0) fx w r ret) = (a.call rt S m0).l + BitVec.ofNat 64 n := fun n ↦ ev_ptr0 (c := a.call rt S m0) n
  have sb : ∀ b ∈ (rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C, KeptB (a.call rt S m0) ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) b := fun _ h ↦ .inl h
  have hTb : ∀ t < 32, [toRB t].all (toOk 1 0 0) = true := by decide
  refine walkO hp he A 0 (fx := ctFx [(".LCPI228_39", [15])]) [] [] (nw := 0) (Ts := [toRB t]) (ranOk_get (List.all_eq_true.mp rbAll t (List.mem_range.mpr ht))) (by rw [Bool.and_eq_true]; exact ⟨by heavy_decide, hTb t ht⟩) rfl nil_ob nil_ob .nil nil_ob
    ⟨H.r12, H.r13.trans (hpt _).symm, trivial⟩ trivial (rregs_ok H.regs rR_len.1 fun _ _ _ ↦ rfl)
    (ctW_ok he A.run rb_ok fun i hi ↦ by have := ct_base (m := st.data) (c := a.call rt S m0) (cs := [(".LCPI228_39", [15])]) (fx := []) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) i hi; rwa [List.append_nil] at this) (alF_ok he (by decide)) fun T hT s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E1 : Eff (a.call rt S m0) ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16), (2448, 2640)] st.data.dmem s1.data.dmem := E1 _ fun _ h ↦ ⟨.inl h, nil_ob⟩
  obtain ⟨S1, hm1, hmore1⟩ := W1.raw
  have J0 : NibIt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4455 t 0 s1 := by
    refine ⟨⟨_, b1, W1.stop⟩, H.kept.eff E1 (by decide) mBl3, W1.regs (.r12, .lit t) (by simp [toRB]), (W1.regs (.r13, .ptr 0 (5328 + 192 * t)) (by simp [toRB])).trans (hpt (5328 + 192 * t)), W1.regs (.rax, .lit 0) (by simp [toRB]),
      rrm_got (l := rR8) hmore1 hm1, H.tabs.eff E1 (by omega) fun u hu ab hab ↦ ?_, fun o ho ↦ ?_, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl <;> simp only <;> omega
    · have h1 := H.kept.mats t ht o ho
      have := W1.fw (o := 2448 + 8 * o) (v := fL (5312 + 192 * t + 8 * o)) (List.mem_map.mpr ⟨o, List.mem_range.mpr ho, rfl⟩) (fe' (c := a.call rt S m0) h1)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 h1)] at this
      show WordAt s1.data.dmem (lf m0 (2432 + 8 * o)) 8 _
      rw [show lf m0 (2432 + 8 * o) = (a.call rt S m0).l + BitVec.ofNat 64 (2432 + 8 * o + 16) from lf_eq (a.call rt S m0) _, show 2432 + 8 * o + 16 = 2448 + 8 * o by omega]
      exact this
  have key : ∀ {n j : Nat} {st : MachineState}, j + n = 24 → 0 < n → NibIt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4455 t j st → (∀ s, NibIt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4568 t 24 s → Goes k s0 M s) → Goes k s0 M st := by
    intro n
    induction n with
    | zero => exact fun _ h ↦ absurd h (Nat.lt_irrefl 0)
    | succ n ih =>
      intro j st hjn _ H fin
      refine H.turn hp he ht (by omega) fun st' H' ↦ ?_
      by_cases h : j = 23
      · subst h; exact fin st' H'
      · rw [ite_eq_right h] at H'
        exact ih (by omega) (by omega) H' fin
  refine key (n := 24) (by decide) (by decide) J0 fun s2 H2 ↦ ?_
  obtain ⟨σ2, A2⟩ := H2.at_
  have hTf : ∀ t < 32, [toRF t].all (toOk 1 0 4576) = true := by decide
  refine walkO hp he A2 4576 (fx := [.got "memcpy"]) [] [] (nw := 0) (Ts := [toRF t]) (ranOk_get (List.all_eq_true.mp rfAll t (List.mem_range.mpr ht))) (by rw [Bool.and_eq_true]; exact ⟨by decide, hTf t ht⟩) rfl nil_ob nil_ob .nil nil_ob
    ⟨H2.r12, H2.r13.trans (hpt _).symm, trivial⟩ trivial trivial trivial trivial fun T hT s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E3 : Eff (a.call rt S m0) ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s2.data.dmem s3.data.dmem := E3 _ fun _ h ↦ ⟨.inl h, nil_ob⟩
  have A3 := W3.call he A2 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  refine cpyG L he A3 (od := 3024) (os := 49872) (n := 768) ((W3.regs (.rdi, .ptr 0 3024) (by simp [toRF])).trans (hpt 3024)) ((W3.regs (.rsi, .ptr 0 49872) (by simp [toRF])).trans (hpt 49872)) (W3.regs (.rdx, .lit 768) (by simp [toRF]))
    (by decide) (by decide) (by decide) (by decide) fun s4 A4 sv4 E4 C4 ↦ ?_
  have E4 := E4 _ sb
  have hTg : ∀ t < 32, [toRG t].all (toOk 0 0 4583) = true := by decide
  refine walkO hp he A4 4583 (fx := []) [] [] (nw := 0) (Ts := [toRG t]) (ranOk_get (List.all_eq_true.mp rgAll t (List.mem_range.mpr ht))) (by rw [Bool.and_eq_true]; exact ⟨rfl, hTg t ht⟩) rfl nil_ob nil_ob .nil nil_ob
    ⟨(sv4 .r12 rfl).trans (W3.regs (.r12, .lit t) (by simp [toRF])), (sv4 .r13 rfl).trans ((W3.regs (.r13, .ptr 0 (5328 + 192 * (t + 1))) (by simp [toRF])).trans ((hpt (5328 + 192 * (t + 1))).trans (hpt (5328 + 192 * (t + 1))).symm)),
      (sv4 .r15 rfl).trans ((W3.regs (.r15, .ptr 0 3024) (by simp [toRF])).trans ((hpt 3024).trans (hpt 3024).symm)), (sv4 .rbx rfl).trans (W3.regs (.rbx, .label "memcpy") (by simp [toRF])), trivial⟩ trivial trivial trivial trivial fun T hT s5 W5 b5 E5 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E5 : Eff (a.call rt S m0) ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s4.data.dmem s5.data.dmem := E5 _ fun _ h ↦ ⟨.inl h, nil_ob⟩
  have A5 := W5.call he A4 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  refine cpyG L he A5 (od := 11472 + 768 * t) (os := 3024) (n := 768) ((W5.regs (.rdi, .ptr 0 (11472 + 768 * t)) (by simp [toRG])).trans (hpt (11472 + 768 * t))) ((W5.regs (.rsi, .ptr 0 3024) (by simp [toRG])).trans (hpt 3024))
    (W5.regs (.rdx, .lit 768) (by simp [toRG])) (by decide) ⟨by omega, by omega⟩ (by decide) (.inr (by omega)) fun s6 A6 sv6 E6 C6 ↦ ?_
  have E6 := E6 _ sb
  have hN : ∀ t < 32, offR nkR [(0, 16), (11472 + 768 * t, 11472 + 768 * t + 768)] = true := by decide
  have K4 := (H2.kept.eff E3 (by decide) mBl3).eff E4 (by decide) mBl3
  have K6 := (K4.eff E5 (by decide) mBl3).eff E6 (hN t ht) mBl3
  have hal : ∀ i l bs, raC[i]? = some (l, bs) → (l, 32) ∈ ProverAsm.Contract.Prove.EntryImage.proveImageAll.aligns → ((alignFact (1 + i) 32).1.eval (oE s6.data (a.call rt S m0) (ctFx raC) [] [] (k + 0))).toNat < (alignFact (1 + i) 32).2 := fun i l bs h1 h2 ↦ by
    have := ctA_ok (m := s6.data) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) he (cs := raC) (fx := []) i (n := 32) (k := 5) h1 h2 rfl (by decide)
    rwa [List.append_nil] at this
  have hTh : ∀ t < 32, [toRH t].all (toOk 6 0 0) = true := by decide
  refine walkO hp he A6 0 (fx := ctFx raC) [] [] (nw := 0) (Ts := [toRH t]) (ranOk_get (List.all_eq_true.mp rhAll t (List.mem_range.mpr ht))) (by rw [Bool.and_eq_true]; exact ⟨by heavy_decide, hTh t ht⟩) rfl nil_ob nil_ob .nil nil_ob
    ⟨(sv6 .r12 rfl).trans (W5.regs (.r12, .lit t) (by simp [toRG])), (sv6 .r13 rfl).trans ((W5.regs (.r13, .ptr 0 (5328 + 192 * (t + 1))) (by simp [toRG])).trans ((hpt (5328 + 192 * (t + 1))).trans (hpt (5328 + 192 * (t + 1))).symm)), trivial⟩ trivial trivial
    (allOf_append (ctW_ok he A6.run ra_ok fun i hi ↦ by have := ct_base (m := s6.data) (c := a.call rt S m0) (cs := raC) (fx := []) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) i hi; rwa [List.append_nil] at this)
      (allOf_of fun w' hw' ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw'
        have h1 : WordAt s6.data.dmem (lf m0 (32 + 8 * j)) 8 _ := K6.low j (List.mem_range.mp hj)
        rw [show lf m0 (32 + 8 * j) = (a.call rt S m0).l + BitVec.ofNat 64 (32 + 8 * j + 16) from lf_eq (a.call rt S m0) _, show 32 + 8 * j + 16 = 48 + 8 * j by omega] at h1
        exact lbytes h1))
    (allOf_append (alF_ok he (by decide)) ⟨hal 0 _ _ rfl (by decide +kernel), hal 1 _ _ rfl (by decide +kernel), trivial⟩) fun T hT s7 W7 b7 E7 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E7 : Eff (a.call rt S m0) ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s6.data.dmem s7.data.dmem := E7 _ fun _ h ↦ ⟨.inl h, nil_ob⟩
  obtain ⟨S7, hm7, hmore7⟩ := W7.raw
  refine cont s7 ⟨⟨_, b7, W7.stop⟩, K6.eff E7 (by decide) mBl3, W7.regs (.r12, .lit (t + 1)) (by simp [toRH]), (W7.regs (.r13, .ptr 0 (5328 + 192 * (t + 1))) (by simp [toRH])).trans (hpt (5328 + 192 * (t + 1))), rrm_got (l := rR) hmore7 hm7, fun r hr i hi ↦ ?_⟩
  have o1 : ∀ {o : Nat}, 16 ≤ o → OffR [(0, 16)] o := fun h ab hab ↦ by obtain rfl := List.mem_singleton.mp hab; simp only; omega
  refine (E7.fbyte (by omega) (o1 (by omega))).trans ?_
  by_cases h : r < 24 * t
  · refine (E6.fbyte (by omega) fun ab hab ↦ ?_).trans ((E5.fbyte (by omega) (o1 (by omega))).trans ((E4.fbyte (by omega) fun ab hab ↦ ?_).trans ((E3.fbyte (by omega) (o1 (by omega))).trans (H2.tabs r h i hi))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl <;> simp only <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl <;> simp only <;> omega
  · obtain ⟨u, rfl⟩ : ∃ u, r = 24 * t + u := ⟨r - 24 * t, by omega⟩
    have hu : u < 24 := by omega
    rw [show 11472 + 32 * (24 * t + u) + i = 11472 + 768 * t + (32 * u + i) by omega, show 0 + (24 * t + u) / 24 = t + u / 24 by omega, show (24 * t + u) % 24 = u % 24 by omega]
    refine (C6 _ (by omega)).trans ((E5.fbyte (by omega) (o1 (by omega))).trans ((C4 _ (by omega)).trans ((E3.fbyte (by omega) (o1 (by omega))).trans ?_)))
    rw [← Nat.add_assoc]
    exact H2.new u hu i hi

/-- **From the matrices to `RowMaps`** (`4427` to `4604`). -/
theorem MatAt.maps (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) (H : MatAt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4427 32 st)
    (cont : ∀ st', MapsAt k rt S a d m0 lines P x sp pf pv B V C w st' → Goes k s0 M st') : Goes k s0 M st := by
  refine H.nibs hp he fun s1 H1 ↦ ?_
  have key : ∀ {n t : Nat} {st : MachineState}, t + n = 32 → 0 < n → NibAt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4439 t st → (∀ s, NibAt k rt S a d m0 lines P x sp pf pv B V C w wi rd 4593 32 s → Goes k s0 M s) → Goes k s0 M st := by
    intro n
    induction n with
    | zero => exact fun _ h ↦ absurd h (Nat.lt_irrefl 0)
    | succ n ih =>
      intro t st htn _ H fin
      refine H.turn hp he L (by omega) fun st' H' ↦ ?_
      by_cases h : t = 31
      · subst h; exact fin st' H'
      · rw [ite_eq_right h] at H'
        exact ih (by omega) (by omega) H' fin
  refine key (n := 32) (by decide) (by decide) H1 fun s2 H2 ↦ ?_
  obtain ⟨σ2, A2⟩ := H2.at_
  have hpt : ∀ {m : MachineData} {fx : List Fx} {w r : List Region} {ret : BitVec 64} (n : Nat), (Sym.ptr 0 (n : Int)).eval (sE m (a.call rt S m0) fx w r ret) = (a.call rt S m0).l + BitVec.ofNat 64 n := fun n ↦ ev_ptr0 (c := a.call rt S m0) n
  refine walk0 hp he A2 4599 (fx := [.got "memcpy"]) riRun (by decide) fun T hT s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E3 : Eff (a.call rt S m0) ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s2.data.dmem s3.data.dmem := E3 _ fun _ h ↦ .inl h
  have A3 := W3.call he A2 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  refine cpyG L he A3 (od := 49872) (os := 11472) (n := 24576) ((W3.regs (.rdi, .ptr 0 49872) (by simp [toRI])).trans (hpt 49872)) ((W3.regs (.rsi, .ptr 0 11472) (by simp [toRI])).trans (hpt 11472)) (W3.regs (.rdx, .lit 24576) (by simp [toRI]))
    (by decide) (by decide) (by decide) (by decide) fun s4 A4 sv4 E4 C4 ↦ ?_
  have E4 := E4 ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) fun _ h ↦ .inl h
  have K4 := (H2.kept.eff E3 (by decide) mBl3).eff E4 (by decide) mBl3
  have r4 : reg s4.data .r12 = lf m0 49856 := (sv4 .r12 rfl).trans ((W3.regs (.r12, .ptr 0 49872) (by simp [toRI])).trans ((hpt 49872).trans (lf_eq (a.call rt S m0) 49856).symm))
  have t4 : ∀ u < 24576, s4.data.dmem.get? ((a.call rt S m0).l + BitVec.ofNat 64 (49872 + u)) = some (UInt8.ofNat (nibbleTable (firstMats x (u / 768) (u / 32 % 24)) (u % 32))) := fun u hu ↦ by
    have o1 : OffR [(0, 16)] (11472 + u) := fun ab hab ↦ by obtain rfl := List.mem_singleton.mp hab; simp only; omega
    have h := H2.tabs (u / 32) (by omega) (u % 32) (Nat.mod_lt _ (by decide))
    rw [show 11472 + 32 * (u / 32) + u % 32 = 11472 + u by omega, show 0 + u / 32 / 24 = u / 768 by omega] at h
    exact (C4 u hu).trans ((E3.fbyte (by omega) o1).trans h)
  refine walk0 hp he A4 4602 (fx := [.got "free"]) rjRun (by decide) fun T hT s5 W5 b5 E5 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E5 : Eff (a.call rt S m0) ((rd, 6144) :: (wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s4.data.dmem s5.data.dmem := E5 _ fun _ h ↦ .inl h
  have A5 := W5.call he A4 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have hn := run_nodup A2.run
  rw [List.nodup_cons, List.nodup_cons] at hn
  refine freeG L.free L.fits he A5 (b := (rd, 6144)) (bl' := (wi, 8192) :: (w, 384) :: mBl a P B V C) ((W5.regs (.rdi, fL 64) (by simp [toRJ])).trans (fe (c := a.call rt S m0) K4.red)) (List.mem_cons_self ..) (.cons _ (.refl _)) hn.1 fun s6 σ6 A6 sv6 E6 ↦ ?_
  have E6 : Eff (a.call rt S m0) ((wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s5.data.dmem s6.data.dmem := E6 _ fun _ h ↦ .inl h
  have E5' : Eff (a.call rt S m0) ((wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s4.data.dmem s5.data.dmem := E5.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)
  have wide6 : FW m0 s6.data 232 wi.toNat := fwSame ((E5'.trans E6).fr (R := [(232, 240)]) (by decide)) (by decide) K4.wide
  refine walkO hp he A6 4604 (fx := []) [] [] (nw := 0) rkRun (by decide) rfl nil_ob nil_ob .nil nil_ob ⟨(sv6 .rbx rfl).trans (W5.regs (.rbx, .label "free") (by simp [toRJ])), trivial⟩ trivial trivial trivial trivial fun T hT s7 W7 b7 E7 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E7 : Eff (a.call rt S m0) ((wi, 8192) :: (w, 384) :: mBl a P B V C) [(0, 16)] s6.data.dmem s7.data.dmem := E7 _ fun _ h ↦ ⟨.inl h, nil_ob⟩
  have A7 := W7.call he A6 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  refine freeG L.free L.fits he A7 (b := (wi, 8192)) (bl' := (w, 384) :: mBl a P B V C) ((W7.regs (.rdi, fL 232) (by simp [toRK])).trans (fe (c := a.call rt S m0) wide6)) (List.mem_cons_self ..) (.cons _ (.refl _)) hn.2.1 fun s8 σ8 A8 sv8 E8 ↦ ?_
  have E8 : Eff (a.call rt S m0) ((w, 384) :: mBl a P B V C) [(0, 16)] s7.data.dmem s8.data.dmem := E8 _ fun _ h ↦ .inl h
  have E58 := (((E5'.trans E6).trans E7).mono (K' := (w, 384) :: mBl a P B V C) (fun _ h ↦ List.mem_cons_of_mem _ h) (W' := [(0, 16)]) (by decide)).trans E8
  have kp : ∀ {o v : Nat}, offR [(o, o + 8)] [(0, 16)] = true → FW m0 s4.data o v → FW m0 s8.data o v := fun ho h ↦ fwSame (E58.fr ho) (by simp [inR]) h
  refine cont s8 ⟨⟨_, A8⟩, K4.held.eff E58 (by decide) fun _ h ↦ List.mem_cons_of_mem _ h, kp (by decide) K4.m, kp (by decide) K4.ptr, ⟨kp (by decide) K4.words.live, kp (by decide) K4.words.top⟩, kp (by decide) K4.segs,
    (sv8 .r12 rfl).trans ((W7.regs (.r12, .reg .r12) (by simp [toRK])).trans ((sv6 .r12 rfl).trans ((W5.regs (.r12, .reg .r12) (by simp [toRJ])).trans r4))), fun t ht o ho i hi ↦ ?_⟩
  have h := t4 (768 * t + 32 * o + i) (by omega)
  rw [show (768 * t + 32 * o + i) / 768 = t by omega, show (768 * t + 32 * o + i) / 32 % 24 = o by omega, show (768 * t + 32 * o + i) % 32 = i by omega] at h
  have h8 : s8.data.dmem.get? (lf m0 49856 + BitVec.ofNat 64 (768 * t + 32 * o + i)) = some (UInt8.ofNat (nibbleTable (firstMats x t o) i)) := by
    rw [show lf m0 49856 = (a.call rt S m0).l + BitVec.ofNat 64 49872 from lf_eq (a.call rt S m0) 49856, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (E58.fbyte (by omega) fun ab hab ↦ by obtain rfl := List.mem_singleton.mp hab; simp only; omega).trans h
  have hlt := ProverX64V3Clmul.KeccakGkr.Layer.TablePass.nibbleTable_lt (firstMats x t o) i
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero, h8]; rfl
  · show ((List.range 1).map fun j ↦ ((s8.data.dmem.get? (_ + BitVec.ofNat 64 j)).getD 0).toNat * 256 ^ j).sum = _
    rw [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, BitVec.add_zero, h8]
    simp only [Option.getD_some, UInt8.toNat_ofNat', Nat.pow_zero, Nat.mul_one, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact Nat.mod_eq_of_lt hlt

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MatAt.maps
