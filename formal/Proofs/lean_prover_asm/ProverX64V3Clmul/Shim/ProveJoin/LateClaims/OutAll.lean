module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutClaim
import ProverAsm.Bus.X64.Balance.Decompose.Need
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The output claim, whole

`out_all`: 5585 to 5841, with one other end, a refused allocation: the claim's twelve words are at 1712 of the frame, its point and its two arrays of weights in new held blocks; the table of the seven is freed.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Contract.Bus.TableInputs (bufBlock)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home OwnSame)
open ProverAsm.Model.KeccakGkr.Stage (weightsOf)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false

public section

/-- Scalars in a buffer of their size. -/
theorem esAt_buf {d d' : DataMem} {own : List (BitVec 64 × Nat)} {q : BitVec 64} {xs : List E} (h : EsAt d q xs) (hs : OwnSame own d d') (hb : ∀ b ∈ bufBlock q (24 * xs.length), b ∈ own) : EsAt d' q xs := by
  by_cases h0 : xs.length = 0
  · rw [List.length_eq_zero_iff.mp h0] at h ⊢
    exact ⟨h.1, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  · exact esAt_same hs (b := (q, 24 * xs.length)) (hb _ (by unfold bufBlock; rw [ite_eq_right (by omega)]; exact List.mem_singleton.mpr rfl)) le_rfl h

theorem esAt_weights {d d' : DataMem} {own : List (BitVec 64 × Nat)} {w : BitVec 64} {wins : Nat → List LeanVM.Protocol.Verifier.Window} {xs : List E} {len n : Nat} (hs : OwnSame own d d') (hb : (w, n) ∈ own) (hn : 24 * len = n)
    (h : EsAt d w (weightsOf wins xs len).toList) : EsAt d' w (weightsOf wins xs len).toList :=
  esAt_same hs hb (by rw [Array.length_toList]; exact Nat.le_of_eq ((congrArg (24 * ·) ProverAsm.Verifier.X64.accW_size).trans hn)) h

section
variable [Host] {rt : Runtime} {S Sr Sf : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop} {t0 buf vals pp To Ti : BitVec 64} {point xs ys : List E}

/-- **The output claim.** -/
theorem out_all {zb zt : Nat} (hzt : 288 ≤ zt) (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k) (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti)
    (V : WinUse S Sf σ T pool wp tb cell sc blocks m0 Ti inWinL LeanVM.Protocol.Verifier.inputWordWindows 27 4096) (N : NibUse S σ T pool wp tb cell sc blocks m0)
    (hpc : st.pc = Host.addrOf (k + 5585)) (K : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' ((buf, 3072) :: own) st.data) (hre : Reaches s0 st) (hr : reg st.data .rbx = t0) (ht : (t0, zt) ∈ own)
    (w1 : WordAt st.data.dmem (fr m0 1352) 8 buf.toNat) (w2 : WordAt st.data.dmem (fr m0 1360) 8 128) (w3 : WordAt st.data.dmem (fr m0 1344) 8 128)
    (p1 : WordAt st.data.dmem (t0 + BitVec.ofNat 64 248) 8 pp.toNat) (p2 : WordAt st.data.dmem (t0 + BitVec.ofNat 64 256) 8 point.length) (p3 : WordAt st.data.dmem (t0 + BitVec.ofNat 64 272) 8 vals.toNat) (p4 : WordAt st.data.dmem (t0 + BitVec.ofNat 64 280) 8 137)
    (hp : EsAt st.data.dmem pp point) (hh : Held own pp (24 * point.length)) (hx : EsAt st.data.dmem buf xs) (hxl : xs.length = 128) (hv : (vals, zb) ∈ own) (hzb : 3288 ≤ zb) (hy : EsAt st.data.dmem vals ys) (hyl : ys.length = 137)
    (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' q w v, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 claimL st.data.dmem 5841 ((v, 98304) :: (w, 38400) :: (bufBlock q (24 * point.length) ++ own)) own σ'' st' →
      FrWords m0 st'.data.dmem 1712 (claimWords point.length q w v (outSum xs ys 36)) → EsAt st'.data.dmem q point → EsAt st'.data.dmem w (weightsOf LeanVM.Protocol.Verifier.outputWordWindows (xs.take 36) 1600).toList →
      EsAt st'.data.dmem v (weightsOf LeanVM.Protocol.Verifier.inputWordWindows ((xs.drop 48).take 27) 4096).toList → (q ≠ 0 ∧ q.toNat % 8 = 0) ∧ (w ≠ 0 ∧ w.toNat % 8 = 0) ∧ (v ≠ 0 ∧ v.toNat % 8 = 0) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have up : ∀ {c : BitVec 64 × Nat}, c ∈ own → c ∈ (buf, 3072) :: own := fun h ↦ List.mem_cons_of_mem _ h
  refine out_point H hpl U hzt (d0 := st.data.dmem) ⟨hpc, K, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, hre⟩ hr (up ht) w1 w2 p1 p2 p3 p4 hp (hh.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, up hb, h⟩) stop fun s1 σ1 q h1 a1 a2 a3 a4 a5 a6 ↦ ?_
  let Q := bufBlock q (24 * point.length)
  have b1 : (buf, 3072) ∈ Q ++ (buf, 3072) :: own := List.mem_append_right _ List.mem_cons_self
  have up1 : ∀ c ∈ (buf, 3072) :: own, c ∈ Q ++ (buf, 3072) :: own := fun _ h ↦ List.mem_append_right _ h
  have x1 : EsAt s1.data.dmem buf xs := esAt_same h1.same List.mem_cons_self (by rw [hxl]) hx
  refine out_weights H hpl U (d0 := s1.data.dmem) ⟨h1.pc, h1.kept, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, h1.reach⟩ a1 a2 a3 b1 x1 hxl stop fun s2 σ2 w h2 c1 c2 c3 f2 c4 c5 c6 c7 c8 ↦ ?_
  have up2 : ∀ c ∈ (buf, 3072) :: own, c ∈ (w, 38400) :: (Q ++ (buf, 3072) :: own) := fun c h ↦ List.mem_cons_of_mem _ (up1 c h)
  have s02 : OwnSame ((buf, 3072) :: own) st.data.dmem s2.data.dmem := h1.same.trans (h2.same.sub up1)
  have y2 : EsAt s2.data.dmem vals ys := esAt_same s02 (b := (vals, zb)) (up hv) (by rw [hyl]; exact hzb) hy
  refine out_sum H hpl N (d0 := s2.data.dmem) ⟨h2.pc, h2.kept, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, h2.reach⟩ c1 c2 c3 (up2 _ List.mem_cons_self) (up2 _ (up hv)) hzb (esAt_same h2.same b1 (by rw [hxl]) x1) hxl y2 hyl fun s3 h3 ↦ ?_
  have pm : ((w, 38400) :: (Q ++ (buf, 3072) :: own)).Perm ((buf, 3072) :: (w, 38400) :: (Q ++ own)) := (List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _)
  have f3 := h3.here.frame
  have t3 := h3.here.same
  refine out_claim H hpl U V (d0 := s3.data.dmem) ⟨h3.here.pc, h3.here.kept.perm pm.symm, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, h3.here.reach⟩ h3.r15 h3.r14 h3.sum (esAt_same t3 (up2 _ List.mem_cons_self) (by rw [hxl]) (esAt_same h2.same b1 (by rw [hxl]) x1)) hxl
    (f3.word rfl (by omega) c4) (f3.word rfl (by omega) (f2.word rfl (by omega) a4)) (f3.word rfl (by omega) c5) (f3.word rfl (by omega) c6) (f3.word rfl (by omega) (f2.word rfl (by omega) (h1.frame.word rfl (by omega) w3))) stop
    fun s4 σ4 v h4 e1 e2 e3 ↦ ?_
  have upo : ∀ c ∈ own, c ∈ (w, 38400) :: (Q ++ own) := fun c h ↦ List.mem_cons_of_mem _ (List.mem_append_right _ h)
  have upq : ∀ c ∈ Q, c ∈ (w, 38400) :: (Q ++ own) := fun c h ↦ List.mem_cons_of_mem _ (List.mem_append_left _ h)
  refine cont s4 σ4 q w v ⟨h4.pc, h4.kept, frSame_add (frSame_add (frSame_add (h1.frame.mono rfl) f2 rfl) f3 rfl) h4.frame rfl, ((s02.sub fun c h ↦ up h).trans (t3.sub fun c h ↦ up2 c (up h))).trans (h4.same.sub upo), h4.reach⟩ e1 ?_ ?_ e2 ⟨a6, c8, e3⟩
  · exact esAt_buf (esAt_buf (esAt_buf a5 h2.same fun c h ↦ List.mem_append_left _ h) t3 fun c h ↦ List.mem_cons_of_mem _ (List.mem_append_left _ h)) h4.same upq
  · exact esAt_weights h4.same List.mem_cons_self rfl (esAt_weights t3 List.mem_cons_self rfl c7)

end

#guard_axioms out_all

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
