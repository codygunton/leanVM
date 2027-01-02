module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndRun
import ProverAsm.Heavy

/-!
# The claim that `prove_layer` leaves: the value (x86-64)

`value1`: from 9382 to the call of `mu_at`: the value in parts, `β` for the products;
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry zeroEntry)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode addScalarSym lf LayerArgs)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb limbN)
open ProverAsm.Bus.X64 (LeafFill.xe)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round hiding toF_add toF_toE
open ToRound ToSkip

set_option Elab.async false

@[expose] public section

/-- The claim's value from the last entry and `β`. -/
def valOf (e : LocalEntry) (b : E) : E := e.t0 + b * (e.t1 + b * e.t2)

/-- `β` in the frame, as the products by it take it. -/
abbrev BK (c : LCall) (b : E) (m : MachineData) : Prop := KarAt m.dmem (lf c.m0 384) (lf c.m0 352) (lf c.m0 160) b

/-- At `mu_at`: the value in parts, `β`, and `s` at `11456`. -/
structure AtMu2 (c : LCall) (s y b : E) (m : MachineData) : Prop where
  rdi : reg m .rdi = c.l + BitVec.ofNat 64 5328
  rsi : reg m .rsi = c.l + BitVec.ofNat 64 11472
  r13 : reg m .r13 = c.l + BitVec.ofNat 64 11472
  rbx : reg m .rbx = (toF b).c1
  br : BR b m
  bk : BK c b m
  s : ElemAt m.dmem (lf c.m0 11456) s

end

public section

theorem xmm_lanes [Kraken.Labels] {m : MachineData} {c : DispCtx} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret a b : BitVec 64} {r : RegMm} (h : XmmAt m r a b) :
    (Sym.vreg r 0).eval (LEnv m c rs ro ret) = a ∧ (Sym.vreg r 1).eval (LEnv m c rs ro ret) = b := ⟨h 0 (by decide), h 1 (by decide)⟩

/-- A word that the walk wrote in the frame, as its leaf has it. -/
theorem wv_got [Kraken.Labels] {m m' : MachineData} {c : LCall} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {S : SState} {o : Nat} (h : ProverX64V3Clmul.Runtime.wroteAt 0 (o + 16) 8 (wv S (o + 16)) S.mem = true) (ho : o + 24 ≤ 74480)
    (hm : Match (LEnv m c.dc rs ro ret) S m') : FW c.m0 m' o ((wv S (o + 16)).eval (LEnv m c.dc rs ro ret)).toNat := by
  show WordAt _ _ _ _
  rw [lf_eq]
  exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write (r := 0) (b := c.l) (sz := 74480) rfl (by omega) (ProverX64V3Clmul.Runtime.wroteAt_get h))

section
variable [Host] {k : Nat} {c : LCall} {P : Ptrs3} {rw' T Q : BitVec 64} {s b : LeanVM.Parameters.E} {np nr : Nat} {cs : List LeanVM.Parameters.E} {K : List Region} {d0 : DataMem} {st s0 : MachineState} {M : MachineState → Prop} {e : LocalEntry}
  {sp : Sponge} {pf : List UInt8} {lines : Nat → BitVec 64 × Nat} {pv : VecHdr} {σ : RtState} {Sa : Nat}

/-- **The value, and the call of `mu_at`** (9382 to its entry). -/
theorem value1 (hp : Placed code k) (he : LEntry c) (A : AtL k c lines (bE T Q K) sp pf pv σ 9382 st) (hd : Hd c P rw' T Q s np nr cs K d0 st.data) (sc : Sc3 c e st.data) (hb : ElemAt st.data.dmem (lf c.m0 1984) b)
    (cont : ∀ st', AtCall k c lines (bE T Q K) sp pf pv σ Layer.MuAt.muAtLabel 9485 st' → Hd c P rw' T Q s np nr cs K d0 st'.data → VP c (valOf e b) st'.data → AtMu2 c s (valOf e b) b st'.data → Goes k s0 M st') : Goes k s0 M st := by
  have hB : ∀ b ∈ bE T Q K, KeptB c (bE T Q K) b := fun _ h ↦ .inl h
  have spl : ∀ {m : MachineData} {o : Nat} {x : LeanVM.Parameters.E}, ElemAt m.dmem (lf c.m0 o) x → SplitAt m.dmem (lf c.m0 o) (lf c.m0 (o + 16)) x := fun {m o x} h ↦ by
    obtain ⟨h0, h1, h2⟩ := ToSkip.elem_words.mp h
    exact ⟨h0, h1, by rw [← lf_add]; exact h2⟩
  -- `t₁ + β t₂`.
  refine walk0 hp he A 0 (fx := [.red]) f1Run (by decide) fun F hF s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have A1 : AtL k c lines (bE T Q K) sp pf pv σ 9440 s1 := ⟨b1, W1.stop⟩
  have E1 := E1 (bE T Q K) hB
  have ha1 : AtOk (oE st.data c [.red] [] [] (k + 0)) (el3 b e.t2 e.t1) atF1 := ((splL_at rfl (spl hb)).append (splL_at rfl (spl sc.t2))).append (splL_at rfl (spl sc.t1))
  obtain ⟨b0, b1', b2⟩ := spl hb
  rw [lf8] at b1'
  have v0 := oE_fl (fx := [.red]) (w := []) (r := []) (j := k + 0) b0
  have v1 := oE_fl (fx := [.red]) (w := []) (r := []) (j := k + 0) b1'
  have v2 := oE_fl (fx := [.red]) (w := []) (r := []) (j := k + 0) b2
  have gg : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toF1.regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  have r12 : reg s1.data .r12 = (toF b).c0 := (gg (v := fL 1984) (by simp [toF1])).trans v0
  have rbx : reg s1.data .rbx = (toF b).c1 := (gg (v := fL 1992) (by simp [toF1])).trans v1
  have r15 : reg s1.data .r15 = (toF b).c2 := (gg (v := fL 2000) (by simp [toF1])).trans v2
  have rdi : reg s1.data .rdi = (toF s).c2 := (gg (v := fL 992) (by simp [toF1])).trans (oE_fl (hd.tw (992, _) (by simp [twL])))
  obtain ⟨S1, hm1, hmo⟩ := W1.raw
  simp only [toF1, Bool.and_eq_true] at hmo
  obtain ⟨⟨⟨⟨⟨hx, l0⟩, l1⟩, l2⟩, t0⟩, t1⟩ := hmo
  have X := xors_got hm1 hx
  have x8 := X (.mm8, [fL 1984], [fL 1992]) (by simp)
  have x9 := X (.mm9, [fL 2000], [fL 1984, fL 1992]) (by simp)
  have x10 := X (.mm10, [fL 1984, fL 2000], [fL 1992, fL 2000]) (by simp)
  have x0 := X (.mm0, [fL 2000], [fL 2000]) (by simp)
  simp only [xe_one, xe_two, v0, v1, v2] at x8 x9 x10 x0
  have p : ∀ n < 3, limb (valE (el3 b e.t2 e.t1) [.m [0] [1], .s [2]]) n = limb (toF (e.t1 + b * e.t2)) n := fun n _ ↦ by rw [val3]
  obtain ⟨_, q0, e0⟩ := laneIs_get l0 (by decide) hm1
  obtain ⟨_, q1, e1⟩ := laneIs_get l1 (by decide) hm1
  obtain ⟨_, q2, e2⟩ := regIs_get l2 hm1
  obtain ⟨_, q3, e3⟩ := laneIs_get t0 (by decide) hm1
  obtain ⟨_, q4, e4⟩ := laneIs_get t1 (by decide) hm1
  rw [isLimb_sound ha1 (by decide) q0, p 0 (by decide)] at e0
  rw [isLimb_sound ha1 (by decide) q1, p 1 (by decide)] at e1
  rw [isLimb_sound ha1 (by decide) q2, p 2 (by decide)] at e2
  rw [of_decide_eq_true q3] at e3
  rw [of_decide_eq_true q4] at e4
  have hd1 := hd.eff E1 (by decide) (by simp) fun _ h ↦ by simp [h]
  have sc1 := sc.eff E1 (by decide)
  -- The value.
  refine walkO hp he A1 9485 (fx := [.red]) [] [] (nw := 0) f2Run (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial ⟨?_, trivial⟩ trivial trivial
    fun F hF s2 W2 b2 E2 ↦ ?_
  · exact vecOk_ln (r := .mm7) (l := [.lit ProverX64V3Clmul.Field.Powers.gSpillLo, .lit ProverX64V3Clmul.Field.Powers.gSpillHi]) (fun _ _ ↦ rfl) fun j hj ↦ by
      have hj : j < 2 := hj
      interval_cases j
      · exact e3
      · exact e4
  obtain rfl := List.mem_singleton.mp hF
  have E2 := E2 (bE T Q K) fun b hb ↦ ⟨hB b hb, fun _ h ↦ absurd h List.not_mem_nil⟩
  have C2 := W2.call he A1 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have hx8 := xmm_lanes (c := c.dc) (rs := [.red].map Fx.reg ++ ([] ++ [])) (ro := roL 1 0 0) (ret := (Host.addrOf (k + 9485)).toBitVec) x8
  have hx9 := xmm_lanes (c := c.dc) (rs := [.red].map Fx.reg ++ ([] ++ [])) (ro := roL 1 0 0) (ret := (Host.addrOf (k + 9485)).toBitVec) x9
  have hx10 := xmm_lanes (c := c.dc) (rs := [.red].map Fx.reg ++ ([] ++ [])) (ro := roL 1 0 0) (ret := (Host.addrOf (k + 9485)).toBitVec) x10
  have hx0 := xmm_lanes (c := c.dc) (rs := [.red].map Fx.reg ++ ([] ++ [])) (ro := roL 1 0 0) (ret := (Host.addrOf (k + 9485)).toBitVec) x0
  have ha2 : AtOk (oE s1.data c [.red] [] [] (k + 9485)) (el3 b (e.t1 + b * e.t2) e.t0) atF2 := by
    have n1 : ∀ i, RowsSums.xorN (limbN (el3 b (e.t1 + b * e.t2) e.t0)) [i] = limbN (el3 b (e.t1 + b * e.t2) e.t0) i := xorN_one _
    have n2 : ∀ i j, RowsSums.xorN (limbN (el3 b (e.t1 + b * e.t2) e.t0)) [i, j] = limbN (el3 b (e.t1 + b * e.t2) e.t0) i ^^^ limbN (el3 b (e.t1 + b * e.t2) e.t0) j := xorN_two _
    refine AtOk.append ?_ (splL_at rfl (spl sc1.t0))
    refine .cons (hx8.1.trans (n1 0).symm) (.cons (hx8.2.trans (n1 1).symm) (.cons (hx9.1.trans (n1 2).symm) (.cons (hx9.2.trans (n2 0 1).symm) (.cons (hx10.1.trans (n2 0 2).symm) (.cons (hx10.2.trans (n2 1 2).symm)
      (.cons (hx0.1.trans (n1 2).symm) (.cons (hx0.2.trans (n1 2).symm) (.cons (e0.trans (n1 3).symm) (.cons (e1.trans (n1 4).symm) (.cons (e2.trans (n1 5).symm) .nil))))))))))
  have g2 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toF2.regs → reg s2.data r = v.eval _ := fun h ↦ W2.regs _ h
  have wd : ∀ {o : Nat} {v : Sym}, (0, o + 16, v) ∈ toF2.words → ∀ {y : BitVec 64}, v.eval (oE s1.data c [.red] [] [] (k + 9485)) = y → FW c.m0 s2.data o y.toNat := fun h _ e ↦ by
    have := W2.fw h e
    rwa [← lf_eq] at this
  have hd2 := hd1.eff E2 (by decide) (by simp) fun _ h ↦ by simp [h]
  have t8 : ∀ {p : BitVec 64} {v : Nat} {d : DataMem} {o : Nat}, WordAt d (lf c.m0 (o + 8)) 8 v → p = lf c.m0 o + 8#64 → WordAt d p 8 v := fun h e ↦ by rw [e, lf8]; exact h
  refine cont s2 C2 hd2 ?_ ⟨(g2 (v := .ptr 0 5328) (by simp [toF2])).trans rfl, (g2 (v := .ptr 0 11472) (by simp [toF2])).trans rfl, (g2 (v := .ptr 0 11472) (by simp [toF2])).trans rfl, (g2 (v := .reg .rbx) (by simp [toF2, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans rbx,
    ⟨(g2 (v := .reg .r12) (by simp [toF2, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans r12, (g2 (v := .reg .r15) (by simp [toF2, ProverX64V3Clmul.KeccakGkr.ProveLayer.same])).trans r15⟩,
    ⟨wd (o := 384) (by simp [toF2]) hx8.1, t8 (wd (o := 392) (by simp [toF2]) hx8.2) rfl, wd (o := 352) (by simp [toF2]) hx9.1, t8 (wd (o := 360) (by simp [toF2]) hx9.2) rfl, wd (o := 160) (by simp [toF2]) hx10.1, t8 (wd (o := 168) (by simp [toF2]) hx10.2) rfl⟩,
    elem_of_split ⟨wd (o := 11456) (v := fL 1416) (by simp [toF2]) (oE_fl (hd1.tw (1416, _) (by simp [twL]))), t8 (wd (o := 11464) (v := fL 1424) (by simp [toF2]) (oE_fl (hd1.tw (1424, _) (by simp [twL])))) rfl,
      wd (o := 11472) (v := .reg .rdi) (by simp [toF2]) rdi⟩⟩
  obtain ⟨S2, hm2, hmo⟩ := W2.raw
  simp only [toF2, Bool.and_eq_true] at hmo
  obtain ⟨⟨⟨ws, i0⟩, i1⟩, i2⟩ := hmo
  have ws := fun o h ↦ List.all_eq_true.mp ws o h
  have q : ∀ n < 3, limb (valE (el3 b (e.t1 + b * e.t2) e.t0) [.m [0] [1], .s [2]]) n = limb (toF (valOf e b)) n := fun n _ ↦ by rw [val3]; rfl
  have j0 := isLimb_sound ha2 (by decide) i0
  have j1 := isLimb_sound ha2 (by decide) i1
  rw [q 0 (by decide), ToRound.ev_xor] at j0
  rw [q 1 (by decide), ToRound.ev_xor] at j1
  split at i2
  swap
  · cases i2
  rename_i r hr
  split at i2
  swap
  · cases i2
  rename_i s' hs'
  have j2 := isLimb_sound ha2 (by decide) i2
  rw [q 2 (by decide)] at j2
  refine ⟨_, _, _, _, _, wv_got (o := 512) (ws 528 (by simp)) (by decide) hm2, wv_got (o := 520) (ws 536 (by simp)) (by decide) hm2, wv_got (o := 192) (ws 208 (by simp)) (by decide) hm2, wv_got (o := 200) (ws 216 (by simp)) (by decide) hm2,
    wv_got (o := 264) (ws 280 (by simp)) (by decide) hm2, j0, j1, fun env z1 z2 ↦ ?_⟩
  refine Eq.trans ?_ j2
  refine (subS_eval (fun u u' hu ↦ ?_) s7 hs').symm
  unfold f7 at hu
  split at hu
  · rename_i e'; cases hu; rw [e']; exact z1.symm
  split at hu
  · rename_i e'; cases hu; rw [e']; exact ((hm2.regs _ _ hr).symm.trans z2.symm)
  · cases hu

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.value1
