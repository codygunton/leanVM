module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndDef
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Calls
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Enter
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.SumFold
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewLoop
import ProverAsm.Heavy

/-!
# The claim that `prove_layer` leaves: the scalars, the challenge, the value (x86-64)

- `EndIn`: the state at 9317 as the rest of the function reads it;
- `TW`: the words of the frame that the code reads at the end, for the claim's point and the releases;
- `sends3`, `draw1`: the last entry's scalars are sent, `β` is drawn.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize DuplexSpec duplexSym addScalarStack)
open ProverAsm.Statement.Transcript (observed sampled)
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry zeroEntry)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode addScalarSym lf LayerArgs)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb inG limbN)
open ProverAsm.Bus.X64 (LeafFill.xe)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round hiding toF_add toF_toE
open Pair (keepO)
open ToRound ToSkip

set_option Elab.async false

@[expose] public section

/-- The words of the frame that the end reads: offset and value. `T` the last tables, `Q` the challenges' buffer, `s` the point of the instances, `np`, `nr` the capacity and the length of the next claim's point. -/
def twL (c : LCall) (P : Ptrs3) (rw' T Q : BitVec 64) (s : E) (np nr : Nat) : List (Nat × Nat) :=
  [(8, P.packW.toNat), (312, 1), (344, P.polys.toNat), (464, rw'.toNat), (600, P.perPack.toNat), (680, 2), (688, P.bound.toNat), (832, P.sums.toNat), (992, (toF s).c2.toNat), (1088, 2), (1096, P.rounds.toNat),
    (1136, 72), (1144, P.eval.toNat), (1160, 14400), (1168, P.split.toNat), (1184, 4800), (1192, P.consts.toNat), (1248, 1), (1256, T.toNat), (1312, 11), (1320, Q.toNat), (1328, 11), (1416, (toF s).c0.toNat),
    (1424, (toF s).c1.toNat), (1432, np), (1440, P.point.toNat), (1448, nr), (1552, 24), (1560, P.basis.toNat), (1576, 24), (1584, P.toField.toNat), (1968, c.out.toNat)]

/-- Their ranges. -/
abbrev twR : List (Nat × Nat) := [(8, 16), (312, 320), (344, 352), (464, 472), (600, 608), (680, 696), (832, 840), (992, 1000), (1088, 1104), (1136, 1152), (1160, 1176), (1184, 1200), (1248, 1264), (1312, 1336), (1416, 1456),
  (1552, 1568), (1576, 1592), (1968, 1976)]

/-- **What the end reads besides what it makes itself**: the frame's words, the challenges, the blocks `K` as in the memory `d0`. -/
structure Hd (c : LCall) (P : Ptrs3) (rw' T Q : BitVec 64) (s : E) (np nr : Nat) (cs : List E) (K : List Region) (d0 : DataMem) (m : MachineData) : Prop where
  tw : ∀ p ∈ twL c P rw' T Q s np nr, FW c.m0 m p.1 p.2
  chal : ElemsAt m.dmem Q 11 fun i ↦ cs.getD i 0
  kept : Same (BlB K) d0 m.dmem

/-- The run's blocks at the end of the rounds. -/
abbrev bE (T Q : BitVec 64) (K : List Region) : List Region := (T, 96) :: (Q, 264) :: K

/-- **The state at 9317.** -/
structure EndIn [Host] (k : Nat) (c : LCall) (P : Ptrs3) (rw' T Q : BitVec 64) (s : E) (np nr : Nat) (e : LocalEntry) (cs : List E) (K : List Region) (d0 : DataMem) (sp : Sponge) (pf : List UInt8) (st : MachineState) : Prop where
  at_ : ∃ lines pv σ, AtL k c lines (bE T Q K) sp pf pv σ 9317 st
  r12 : reg st.data .r12 = 1#64
  r13 : reg st.data .r13 = T
  r15 : reg st.data .r15 = c.ps
  hd : Hd c P rw' T Q s np nr cs K d0 st.data
  ent : EntryAt st.data.dmem T e

/-- The transcript after the three scalars. -/
def sp3 (sp : Sponge) (e : LocalEntry) : Sponge := observed (observed (observed sp e.t0) e.t1) e.t2
def pf3 (pf : List UInt8) (e : LocalEntry) : List UInt8 := pf ++ e.t0.toBytes ++ e.t1.toBytes ++ e.t2.toBytes

/-- The three scalars in the frame. -/
structure Sc3 (c : LCall) (e : LocalEntry) (m : MachineData) : Prop where
  t0 : ElemAt m.dmem (lf c.m0 3008) e.t0
  t1 : ElemAt m.dmem (lf c.m0 3032) e.t1
  t2 : ElemAt m.dmem (lf c.m0 3056) e.t2

/-- **The value `y` in parts**: its limbs `0` and `1` are sums of two words, and the code's term `s7` is its limb `2`. -/
structure VP [Kraken.Labels] (c : LCall) (y : E) (m : MachineData) : Prop where
  parts : ∃ u0 u1 w0 w1 z : BitVec 64, FW c.m0 m 512 u0.toNat ∧ FW c.m0 m 520 u1.toNat ∧ FW c.m0 m 192 w0.toNat ∧ FW c.m0 m 200 w1.toNat ∧ FW c.m0 m 264 z.toNat ∧ u0 ^^^ w0 = (toF y).c0 ∧ u1 ^^^ w1 = (toF y).c1 ∧
    ∀ env : Env, (fL 264).eval env = z → env.regs .r14 = reg m .r14 → s7.eval env = (toF y).c2

/-- `β` in registers. -/
structure BR (b : E) (m : MachineData) : Prop where
  r12 : reg m .r12 = (toF b).c0
  r15 : reg m .r15 = (toF b).c2

end

public section

theorem twL_in {c : LCall} {P : Ptrs3} {rw' T Q : BitVec 64} {s : E} {np nr : Nat} {p : Nat × Nat} (hp : p ∈ twL c P rw' T Q s np nr) : inR twR p.1 8 = true := by
  have h : p.1 ∈ (twL c P rw' T Q s np nr).map Prod.fst := List.mem_map_of_mem hp
  rw [show (twL c P rw' T Q s np nr).map Prod.fst = [8, 312, 344, 464, 600, 680, 688, 832, 992, 1088, 1096, 1136, 1144, 1160, 1168, 1184, 1192, 1248, 1256, 1312, 1320, 1328, 1416, 1424, 1432, 1440, 1448, 1552, 1560, 1576, 1584, 1968] from rfl] at h
  exact List.all_eq_true.mp (by decide : ([8, 312, 344, 464, 600, 680, 688, 832, 992, 1088, 1096, 1136, 1144, 1160, 1168, 1184, 1192, 1248, 1256, 1312, 1320, 1328, 1416, 1424, 1432, 1440, 1448, 1552, 1560, 1576, 1584, 1968].all fun o ↦ inR twR o 8) = true) _ h

section
variable [Kraken.Labels] {c : LCall} {P : Ptrs3} {rw' T Q : BitVec 64} {s : E} {np nr : Nat} {cs : List E} {K K' : List Region} {d0 : DataMem} {m m' : MachineData} {W : List (Nat × Nat)} {e : LocalEntry} {y : E}

/-- Across a stretch that keeps these words and blocks. -/
theorem Hd.eff (H : Hd c P rw' T Q s np nr cs K d0 m) (E1 : Eff c K' W m.dmem m'.dmem) (hW : offR twR W = true) (hQ : (Q, 264) ∈ K') (hK : ∀ b ∈ K, b ∈ K') : Hd c P rw' T Q s np nr cs K d0 m' where
  tw p hp := fwSame (E1.fr hW) (twL_in hp) (H.tw p hp)
  chal := Rows.ElemsAt.congr H.chal fun i hi ↦ E1.blk hQ _ (inRange_of_lt _ (show i < 264 by omega))
  kept q hq := (E1.bls hK q hq).trans (H.kept q hq)

theorem Sc3.eff (H : Sc3 c e m) (E1 : Eff c K' W m.dmem m'.dmem) (hW : offR [(3008, 3080)] W = true) : Sc3 c e m' :=
  have h := E1.fr hW
  ⟨_root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.ElemAt.congr h (by decide) H.t0, _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.ElemAt.congr h (by decide) H.t1, _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.ElemAt.congr h (by decide) H.t2⟩

theorem VP.eff (H : VP c y m) (E1 : Eff c K' W m.dmem m'.dmem) (hW : offR [(192, 208), (264, 272), (512, 528)] W = true) (h14 : reg m' .r14 = reg m .r14) : VP c y m' := by
  obtain ⟨u0, u1, w0, w1, z, a1, a2, a3, a4, a5, a6, a7, a8⟩ := H.parts
  have h := E1.fr hW
  exact ⟨u0, u1, w0, w1, z, fwSame h (by decide) a1, fwSame h (by decide) a2, fwSame h (by decide) a3, fwSame h (by decide) a4, fwSame h (by decide) a5, a6, a7, fun env b1 b2 ↦ a8 env b1 (b2.trans h14)⟩

/-- The registers' checks by sums of words. -/
theorem xors_got {env : Env} {S : SState} (hm : Match env S m') {vs : List (RegMm × List Sym × List Sym)} (h : xors vs S = true) :
    ∀ p ∈ vs, XmmAt m' p.1 (LeafFill.xe env p.2.1) (LeafFill.xe env p.2.2) := fun p hp ↦ by
  have h := List.all_eq_true.mp h p hp
  split at h
  · rename_i a b hv
    rw [Bool.and_eq_true, List.isPerm_iff, List.isPerm_iff] at h
    have := vecOk_xmm (hm.vregs _ _ hv)
    rwa [← ProverAsm.Bus.X64.LeafFill.xl_eval a, ← ProverAsm.Bus.X64.LeafFill.xl_eval b, ProverAsm.Bus.X64.LeafFill.xe_perm h.1, ProverAsm.Bus.X64.LeafFill.xe_perm h.2, ProverAsm.Bus.X64.LeafFill.xe_flat,
      ProverAsm.Bus.X64.LeafFill.xe_flat] at this
  · cases h

theorem xe_one {env : Env} (s : Sym) : LeafFill.xe env [s] = s.eval env := BitVec.xor_zero
theorem xe_two {env : Env} (s t : Sym) : LeafFill.xe env [s, t] = s.eval env ^^^ t.eval env := congrArg _ BitVec.xor_zero

/-- The elements `b`, `x`, `a` of a product's checks. -/
@[expose] def el3 (b x a : E) (n : Nat) : ProverAsm.FieldE.F192 := toF ([b, x, a].getD n 0)

omit [Kraken.Labels] in
/-- `b x + a`. -/
theorem val3 (b x a : E) : valE (el3 b x a) [.m [0] [1], .s [2]] = toF (a + b * x) := by
  rw [add_comm, toF_step]
  show (ProverAsm.FieldE.mul (RowsSums.sumE _ [0]) (RowsSums.sumE _ [1])).add ((RowsSums.sumE _ [2]).add _) = _
  rw [RowsSums.sumE_one, RowsSums.sumE_one, RowsSums.sumE_one]
  exact congrArg _ (RowsSums.add_zeroE _)

end

section
variable [Host] {k : Nat} {c : LCall} {P : Ptrs3} {rw' T Q : BitVec 64} {s : LeanVM.Parameters.E} {np nr : Nat} {cs : List LeanVM.Parameters.E} {K : List Region} {d0 : DataMem} {st s0 : MachineState} {M : MachineState → Prop} {e : LocalEntry}
  {sp : Sponge} {pf : List UInt8} {lines : Nat → BitVec 64 × Nat} {pv : VecHdr} {σ : RtState} {Sa : Nat}

theorem oE_fl {m : MachineData} {fx : List Fx} {w r : List Ob} {j o : Nat} {x : BitVec 64} (h : FW c.m0 m o x.toNat) : (fL o).eval (oE m c fx w r j) = x := fe h

/-- **The last entry's scalars are sent** (9317 to 9354). -/
theorem sends3 (hp : Placed code k) (he : LEntry c) (hadd : AddScalarAt c.rt Sa) (hSa : Fits c (addScalarStack Sa)) (hgr : sp.ground = none) (hlen : pf.length + 72 < 2 ^ 61) (H : EndIn k c P rw' T Q s np nr e cs K d0 sp pf st)
    (cont : ∀ st' lines pv σ, AtL k c lines (bE T Q K) (sp3 sp e) (pf3 pf e) pv σ 9354 st' → reg st'.data .r15 = c.ps → Hd c P rw' T Q s np nr cs K d0 st'.data → Sc3 c e st'.data → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨lines, pv, σ, A⟩ := H.at_
  have hT : (T, 96) ∈ bE T Q K := List.mem_cons_self ..
  have hB : ∀ b ∈ bE T Q K, KeptB c (bE T Q K) b := fun _ h ↦ .inl h
  have hlb : ∀ y : LeanVM.Parameters.E, y.toBytes.length = 24 := ProverAsm.Bus.X64.ProductsInto.E.toBytes_length
  have og := ProverAsm.Transcript.X64Tier.AddRoot.observed_ground
  refine walkO hp he A 9348 (fx := []) [] [⟨(T, 96), 0, 96⟩] (nw := 0) e1Run (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact ⟨.inl hT, Nat.succ_pos 95, Nat.le_refl 96⟩) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) ⟨H.r12, ?_, trivial⟩ trivial trivial trivial trivial fun F hF s1 W1 b1 E1 ↦ ?_
  · refine H.r13.trans ?_
    show T = (T + BitVec.ofNat 64 0) + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
  obtain rfl := List.mem_singleton.mp hF
  have C1 := W1.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E1 := E1 (bE T Q K) fun b hb ↦ ⟨hB b hb, fun _ h ↦ absurd h List.not_mem_nil⟩
  have h15 : reg s1.data .r15 = c.ps := (W1.regs (.r15, .reg .r15) (by simp [toAdd, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans H.r15
  have hds := H.hd.eff E1 (by decide) (by simp) fun _ h ↦ by simp [h]
  have ht : ∀ i < 3, ∀ n < 3, WordAt s1.data.dmem (c.l + BitVec.ofNat 64 (3024 + 24 * i) + BitVec.ofNat 64 (8 * n)) 8 (limb (toF ([e.t0, e.t1, e.t2].getD i 0)) n).toNat := fun i hi n hn ↦ by
    have hel : ElemAt st.data.dmem (T + BitVec.ofNat 64 (24 * (i + 1))) ([e.t0, e.t1, e.t2].getD i 0) := by
      obtain ⟨-, a1, a2, a3⟩ := H.ent
      interval_cases i
      · exact a1
      · exact a2
      · exact a3
    have h := elem_limb hel hn
    have := W1.fw (o := 3024 + 8 * (3 * i + n)) (v := .load 1 (24 + 8 * (3 * i + n)) 8) (List.mem_map.mpr ⟨3 * i + n, List.mem_range.mpr (by omega), rfl⟩) (ld_eval (i := 1) (b := (T + BitVec.ofNat 64 0, 96)) rfl (by
      rw [show T + BitVec.ofNat 64 0 = T from BitVec.add_zero _, show 24 + 8 * (3 * i + n) = 24 * (i + 1) + 8 * n by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact h))
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 3024 + 24 * i + 8 * n = 3024 + 8 * (3 * i + n) by omega]
  have sc : Sc3 c e s1.data := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [lf_eq]
    · exact Rows.Round.elem_words (ht 0 (by decide)) fun _ _ ↦ rfl
    · exact Rows.Round.elem_words (ht 1 (by decide)) fun _ _ ↦ rfl
    · exact Rows.Round.elem_words (ht 2 (by decide)) fun _ _ ↦ rfl
  have fe' : ∀ {m : MachineData} {o : Nat} {y : LeanVM.Parameters.E}, ElemAt m.dmem (lf c.m0 o) y → ElemAt m.dmem (c.l + BitVec.ofNat 64 (o + 16)) y := fun h ↦ by rwa [lf_eq] at h
  have rsi : ∀ {m : MachineData} {r : List Ob} {j o : Nat}, (Sym.ptr 0 (o : Int)).eval (oE m c [] [] r j) = c.l + BitVec.ofNat 64 o := fun {m r j o} ↦ by
    show c.l + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast]
  -- The first scalar.
  refine addG hadd hSa he C1 call_9347 ((W1.regs (.rdi, .reg .r15) (by simp [toAdd, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans H.r15) (o := 3024) ((W1.regs (.rsi, .ptr 0 3024) (by simp [toAdd, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans rsi) (by decide) (by decide) (fe' sc.t0) hgr (by omega)
    fun s2 σ2 pv2 A2 sv2 E2 ↦ ?_
  have E2 := E2 (bE T Q K) fun _ h ↦ h
  have sc2 := sc.eff E2 (by decide)
  have hd2 := hds.eff E2 (by decide) (by simp) fun _ h ↦ by simp [h]
  refine walk0 hp he A2 9351 (fx := []) e2Run (by decide) fun F hF s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have C3 := W3.call he A2 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E3 := E3 (bE T Q K) hB
  have h15c : reg s3.data .r15 = c.ps := (W3.regs (.r15, .reg .r15) (by simp [toAdd, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans ((sv2 .r15 rfl).trans h15)
  -- The second.
  refine addG hadd hSa he C3 call_9350 ((W3.regs (.rdi, .reg .r15) (by simp [toAdd, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans ((sv2 .r15 rfl).trans h15)) (o := 3048) ((W3.regs (.rsi, .ptr 0 3048) (by simp [toAdd, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans rsi) (by decide) (by decide)
    (fe' (sc2.eff E3 (by decide)).t1) ((og _ _).trans hgr) (by rw [List.length_append, hlb]; omega) fun s4 σ4 pv4 A4 sv4 E4 ↦ ?_
  have E4 := E4 (bE T Q K) fun _ h ↦ h
  have sc4 := (sc2.eff E3 (by decide)).eff E4 (by decide)
  have hd4 := (hd2.eff E3 (by decide) (by simp) fun _ h ↦ by simp [h]).eff E4 (by decide) (by simp) fun _ h ↦ by simp [h]
  refine walk0 hp he A4 9354 (fx := []) e3Run (by decide) fun F hF s5 W5 b5 E5 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have C5 := W5.call he A4 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E5 := E5 (bE T Q K) hB
  have h15e : reg s5.data .r15 = c.ps := (W5.regs (.r15, .reg .r15) (by simp [toAdd, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans ((sv4 .r15 rfl).trans h15c)
  -- The third.
  refine addG hadd hSa he C5 call_9353 ((W5.regs (.rdi, .reg .r15) (by simp [toAdd, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans ((sv4 .r15 rfl).trans h15c)) (o := 3072) ((W5.regs (.rsi, .ptr 0 3072) (by simp [toAdd, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans rsi) (by decide) (by decide)
    (fe' (sc4.eff E5 (by decide)).t2) ((og _ _).trans ((og _ _).trans hgr)) (by rw [List.length_append, List.length_append, hlb, hlb]; omega) fun s6 σ6 pv6 A6 sv6 E6 ↦ ?_
  have E6 := E6 (bE T Q K) fun _ h ↦ h
  exact cont s6 _ _ _ A6 ((sv6 .r15 rfl).trans h15e) ((hd4.eff E5 (by decide) (by simp) fun _ h ↦ by simp [h]).eff E6 (by decide) (by simp) fun _ h ↦ by simp [h]) ((sc4.eff E5 (by decide)).eff E6 (by decide))

omit [Host] in
/-- No challenge of a grind waits after a scalar. -/
theorem sp3_ground (hgr : sp.ground = none) : (sp3 sp e).ground = none :=
  have og := ProverAsm.Transcript.X64Tier.AddRoot.observed_ground
  (og _ _).trans ((og _ _).trans ((og _ _).trans hgr))

/-- **`β` is drawn** (9354 to 9382). -/
theorem draw1 (hp : Placed code k) (he : LEntry c) (hdup : DuplexSpec) (hgr : sp.ground = none) (A : AtL k c lines (bE T Q K) sp pf pv σ 9354 st) (h15 : reg st.data .r15 = c.ps) (hd : Hd c P rw' T Q s np nr cs K d0 st.data)
    (sc : Sc3 c e st.data) (cont : ∀ st', AtL k c lines (bE T Q K) (sampled sp).2 pf pv σ 9382 st' → Hd c P rw' T Q s np nr cs K d0 st'.data → Sc3 c e st'.data → ElemAt st'.data.dmem (lf c.m0 1984) (sampled sp).1 → Goes k s0 M st') :
    Goes k s0 M st := by
  refine Goes.cps (P := fun s1 ↦ AtL k c lines (bE T Q K) sp pf pv σ 9356 s1 ∧ s1.data.dmem = st.data.dmem ∧ reg s1.data .r15 = c.ps ∧ reg s1.data .rax = 0)
    (fun R cont ↦ take_ground e4gRun hp he A h15 hgr fun s1 a1 a2 a3 a4 ↦ cont s1 ⟨a1, a2, (a3 .r15 (List.mem_cons_self ..)).trans h15, a4⟩) ?_
  rintro s1 ⟨A1, hm1, h15a, hax⟩
  refine walkO hp he A1 9382 (fx := []) [] [] (nw := 0) e4Run (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) ⟨hax, trivial⟩ trivial trivial trivial trivial
    fun F hF s2 W2 b2 E2 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have C2 := W2.call he A1 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E2 := E2 (bE T Q K) fun b hb ↦ ⟨.inl hb, fun _ h ↦ absurd h List.not_mem_nil⟩
  rw [hm1] at E2
  refine duplexG hdup he C2 (o := 2000) ((W2.regs (.rdi, .ptr 0 2000) (by simp [toDup])).trans rfl) ((W2.regs (.rsi, .reg .r15) (by simp [toDup])).trans h15a) (by decide) (by decide) hgr fun s3 A3 _ E3 hb ↦ ?_
  have E3 := E3 (bE T Q K) fun _ h ↦ h
  exact cont s3 A3 ((hd.eff E2 (by decide) (by simp) fun _ h ↦ by simp [h]).eff E3 (by decide) (by simp) fun _ h ↦ by simp [h]) ((sc.eff E2 (by decide)).eff E3 (by decide)) (by rw [lf_eq]; exact hb)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.sends3
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.draw1
