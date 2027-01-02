module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Room
import ProverAsm.Runtime.Fragment
import ProverAsm.Bus.X64.Sret.Bufs
import ProverAsm.Heavy

/-!
# One form added to the running one

`add_form`: from the return of the new form's `scaled` to the next table or the next form: the frame's words at 320 are the sum's, and the new form's buffers are free.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.RawVec
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit
open ProverAsm.Model.Bus.Balance (BusForm)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4000

/-- The frame's ranges that the sum writes. -/
public abbrev addW : List (Nat × Nat) := [(112, 120), (192, 200), (344, 392), (816, 824), (848, 856), (1680, 1696)]

public section

/-- The middle of a list without repetition, taken out. -/
theorem filter_mid {L P X : List (BitVec 64 × Nat)} (h : (L ++ (P ++ X)).Nodup) : (L ++ (P ++ X)).filter (· ∉ P) = L ++ X := by
  obtain ⟨-, h1, h2⟩ := List.nodup_append.mp h
  obtain ⟨-, -, h3⟩ := List.nodup_append.mp h1
  have e1 : L.filter (· ∉ P) = L := List.filter_eq_self.mpr fun x hx ↦ by simpa using fun hp ↦ h2 x hx x (List.mem_append_left _ hp) rfl
  have e2 : X.filter (· ∉ P) = X := List.filter_eq_self.mpr fun x hx ↦ by simpa using fun hp ↦ h3 x hp x hx rfl
  have e3 : P.filter (· ∉ P) = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by simpa using hx
  rw [List.filter_append, List.filter_append, e1, e2, e3, List.nil_append]

/-- Products whose buffer stayed. -/
theorem prods_keep {d d' : DataMem} {p : BitVec 64} {cap : Nat} {ps : List (Nat × Nat × E)} (h : ProdsAt d p ps) (hl : ps.length ≤ cap) (hs : OwnSame (prodBlock p cap) d d') : ProdsAt d' p ps :=
  ProverAsm.Bus.X64.Sret.prodsAt_congr h fun i hi ↦ hs (p, 40 * cap) (by unfold prodBlock; rw [ite_eq_right (show ¬ cap = 0 by omega)]; exact List.mem_singleton.mpr rfl) _ (inRange_lt' (by simp only; omega))

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {rest : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}
  {b : Bool} {t p cf pf cg pg : BitVec 64} {n cap : Nat} {f g : BusForm}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **One form added to the running one.** -/
theorem add_form (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hgrow : Runtime.ReserveStopFor Runtime.AllocAbort coreReserveSym 40 8 rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k)
    (stop : ∀ c st', Reaches s0 c → c.pc = Kraken.label! coreReserveSym → Reaches c st' → Runtime.AllocAbort st' → R st')
    (hpc : st.pc = Host.addrOf (k + at2 b 4983 5125)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' (formBlocks cf n pf cap ++ (formBlocks cg n pg g.prods.length ++ rest)) st.data) (hs : Reaches s0 st)
    (r1 : reg st.data .r15 = t) (r2 : reg st.data .rbp = p) (r3 : b = true → reg st.data .rbx = BitVec.ofNat 64 f.prods.length) (hnf : f.coeffs.size = n) (hng : g.coeffs.size = n) (h0 : 0 < n) (hn : n < 2 ^ 52) (hfew : f.prods.length + g.prods.length < 2 ^ 52)
    (F : FrWords m0 st.data.dmem 320 (formWords n cf cap pf f.prods.length f.constant)) (G : FrWords m0 st.data.dmem 1344 (formWords n cg g.prods.length pg g.prods.length g.constant))
    (DF : FormData st.data.dmem cap cf pf f) (DG : FormData st.data.dmem g.prods.length cg pg g)
    (cont : ∀ st' σ'' cap' pf', st'.pc = Host.addrOf (k + at2 b 5107 4908) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (formBlocks cf n pf' cap' ++ rest) st'.data → reg st'.data .r15 = t → reg st'.data .rbp = p →
      reg st'.data .r13 = fr m0 1344 → (b = false → reg st'.data .rbx = BitVec.ofNat 64 (addForm f g).prods.length) → FrWords m0 st'.data.dmem 320 (formWords n cf cap' pf' (addForm f g).prods.length (addForm f g).constant) →
      FormData st'.data.dmem cap' cf pf' (addForm f g) → FrSame m0 addW st.data.dmem st'.data.dmem → OwnSame rest st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let xs := f.coeffs.toList
  let ys := g.coeffs.toList
  have lx : xs.length = n := by rw [Array.length_toList, hnf]
  have ly : ys.length = n := by rw [Array.length_toList, hng]
  let own := formBlocks cf n pf cap ++ (formBlocks cg n pg g.prods.length ++ rest)
  have nd : own.Nodup := own_nodup h
  have m1 : (cf, 24 * n) ∈ own := List.mem_cons_self
  have m2 : (cg, 24 * n) ∈ own := List.mem_append_right _ List.mem_cons_self
  have nd1 : (cf, 24 * n) ∉ prodBlock pf cap ++ ((cg, 24 * n) :: (prodBlock pg g.prods.length ++ rest)) := (List.nodup_cons.mp nd).1
  have nd2 : (prodBlock pf cap ++ ((cg, 24 * n) :: (prodBlock pg g.prods.length ++ rest))).Nodup := (List.nodup_cons.mp nd).2
  obtain ⟨nd3, nd4, nd5⟩ := List.nodup_append.mp nd2
  obtain ⟨nd6, nd7⟩ := List.nodup_cons.mp nd4
  obtain ⟨nd8, nd9, nd10⟩ := List.nodup_append.mp nd7
  have wcf := (own_live h m1).2.1
  have g9 : ∀ i < 9, WordAt st.data.dmem (fr m0 (1344 + 8 * i)) 8 ((formWords n cg g.prods.length pg g.prods.length g.constant).getD i 0).toNat := G
  refine sum H hpl hpc h hs r1 r2 r3 G (F 2 (show 2 < 9 by omega)) (F 1 (show 1 < 9 by omega)) (fun e ↦ ?_) (by omega) (x := fun e j ↦ lim (xs.getD e 0) j) (y := fun e j ↦ lim (ys.getD e 0) j)
    ⟨m1, m2, fun e ↦ nd1 (List.mem_append_right _ (e ▸ List.mem_cons_self)), le_rfl, le_rfl⟩ (fun e he ↦ limbs_at DF.coeffs e (by rw [lx]; exact he)) (fun e he ↦ limbs_at DG.coeffs e (by rw [ly]; exact he)) fun st1 d0 h1 hk1 A f1 o1 w1 w2 re1 ↦ ?_
  · have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat] at this
    have this : n % 2 ^ 64 = 18446744073709551615 := this
    omega
  -- the blocks' bytes but those of the running form's coefficients
  have same1 : ∀ d ∈ own, d ≠ (cf, 24 * n) → ∀ q, InRange d.1 d.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun d hd hne q hq ↦
    (A.same q (h.own_stk H hd hq) fun hx ↦ hne (own_eq h hd m1 hq hx)).trans (o1 q (h.own_stk H hd hq))
  have E1 : EsAt st1.data.dmem cf (addForm f g).coeffs.toList := by
    have e0 : (addForm f g).coeffs.toList = xs.zipWith (· + ·) ys := Array.toList_zipWith
    have hl : (xs.zipWith (· + ·) ys).length = n := by rw [List.length_zipWith, lx, ly, Nat.min_self]
    rw [e0]
    refine esAt_limbs (by rw [hl]; exact wcf) fun e he j hj ↦ ?_
    rw [hl] at he
    have hw := A.done e he j hj
    rw [ite_eq_left he, ← lim_add] at hw
    rw [show (xs.zipWith (· + ·) ys).getD e 0 = xs.getD e 0 + ys.getD e 0 by simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem (show e < xs.length by omega), List.getElem?_eq_getElem (show e < ys.length by omega)]]
    exact hw
  let c : Car := ⟨t, p, BitVec.ofNat 64 f.prods.length, BitVec.ofNat 64 n, cg, BitVec.ofNat 64 g.prods.length, lim g.constant 0, lim g.constant 1, lim g.constant 2⟩
  have P1 : ProdsAt st1.data.dmem pf f.prods := prods_keep DF.prods DF.fits fun d hd ↦ same1 d (List.mem_cons_of_mem _ (List.mem_append_left _ hd)) fun e ↦ nd1 (e ▸ List.mem_append_left _ hd)
  have Q1 : ProdsAt st1.data.dmem pg g.prods := prods_keep DG.prods le_rfl fun d hd ↦ same1 d (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd))) fun e ↦ nd1 (e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd)))
  have F1 := (F.keep f1 rfl (by show 320 + 72 ≤ 2888; omega)).keep A.frame rfl (by show 320 + 72 ≤ 2888; omega)
  have v1 : WordAt st1.data.dmem (fr m0 112) 8 (BitVec.ofNat 64 g.prods.length).toNat := A.frame.word rfl (by omega) w1
  have v2 : WordAt st1.data.dmem (fr m0 192) 8 pg.toNat := A.frame.word rfl (by omega) w2
  -- the new form's coefficients are freed
  refine free_coeffs H hfree hSr hpl h1 hk1 re1 A.car (fun e ↦ ?_) m2 fun st2 σ2 h2 hk2 M2 f2 o2 re2 ↦ ?_
  · exact absurd ((nat_eq (y := 0) (by omega) (by omega)).mp e) (by omega)
  have e2 : own.filter (· ∉ [(cg, 24 * n)]) = formBlocks cf n pf cap ++ (prodBlock pg g.prods.length ++ rest) := filter_mid (P := [(cg, 24 * n)]) nd
  rw [e2] at hk2 o2
  have nn2 := own_nodup hk2
  have F2 := F1.keep f2 rfl (by show 320 + 72 ≤ 2888; omega)
  have v3 : WordAt st2.data.dmem (fr m0 112) 8 (BitVec.ofNat 64 g.prods.length).toNat := f2.word rfl (by omega) v1
  have v4 : WordAt st2.data.dmem (fr m0 192) 8 pg.toNat := f2.word rfl (by omega) v2
  have P2 : ProdsAt st2.data.dmem pf f.prods := prods_keep P1 DF.fits fun d hd ↦ o2 d (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
  have Q2 : ProdsAt st2.data.dmem pg g.prods := prods_keep Q1 le_rfl fun d hd ↦ o2 d (List.mem_append_right _ (List.mem_append_left _ hd))
  have E2 : EsAt st2.data.dmem cf (addForm f g).coeffs.toList := ProverAsm.Bus.X64.Sret.esAt_congr E1 fun i hi ↦ o2 (cf, 24 * n) List.mem_cons_self _ (inRange_lt' ?_)
  swap
  · have : (addForm f g).coeffs.toList.length = n := by show (Array.zipWith _ _ _).toList.length = n; rw [Array.length_toList, Array.size_zipWith, hnf, hng, Nat.min_self]
    rwa [this] at hi
  -- the constants and the products
  refine copy_room H hcpy hgrow hSr hpl stop h2 hk2 re2 M2 F2 v4 P2 Q2 DF.fits DF.cap hfew DF.pptr (fun d hd ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hd)) (fun d hd ↦ List.mem_append_right _ (List.mem_append_left _ hd))
    (fun d hd hd' ↦ (List.nodup_append.mp nn2).2.2 d (List.mem_cons_of_mem _ hd) d (List.mem_append_left _ hd') rfl) fun st3 σ3 cap' pf' h3 hk3 R3 F3 P3 hfit hcap hptr f3 o3 re3 ↦ ?_
  have e3 : (formBlocks cf n pf cap ++ (prodBlock pg g.prods.length ++ rest)).filter (· ∉ prodBlock pf cap) = (cf, 24 * n) :: (prodBlock pg g.prods.length ++ rest) := filter_mid (L := [(cf, 24 * n)]) nn2
  rw [e3] at hk3 o3
  have pm : (prodBlock pf' cap' ++ (cf, 24 * n) :: (prodBlock pg g.prods.length ++ rest)).Perm (formBlocks cf n pf' cap' ++ (prodBlock pg g.prods.length ++ rest)) := List.perm_middle
  have nn3 := pm.nodup_iff.mp (own_nodup hk3)
  replace hk3 := hk3.sub (fun d hd ↦ pm.mem_iff.mpr hd) nn3
  have v5 : WordAt st3.data.dmem (fr m0 112) 8 (BitVec.ofNat 64 g.prods.length).toNat := f3.word rfl (by omega) v3
  have v6 : WordAt st3.data.dmem (fr m0 192) 8 pg.toNat := f3.word rfl (by omega) v4
  -- the new form's products are freed
  refine free_prods H hfree hSr hpl h3 hk3 re3 (by omega) R3.t R3.p R3.free R3.new R3.form R3.old v5 v6 (fun d hd ↦ List.mem_append_right _ (List.mem_append_left _ hd)) fun st4 σ4 h4 hk4 a1 a2 a3 a4 a5 f4 o4 re4 ↦ ?_
  have e4 : (formBlocks cf n pf' cap' ++ (prodBlock pg g.prods.length ++ rest)).filter (· ∉ prodBlock pg g.prods.length) = formBlocks cf n pf' cap' ++ rest := filter_mid nn3
  rw [e4] at hk4 o4
  have hl : (addForm f g).prods.length = f.prods.length + g.prods.length := List.length_append
  have hc : (addForm f g).coeffs.toList.length = n := by show (Array.zipWith _ _ _).toList.length = n; rw [Array.length_toList, Array.size_zipWith, hnf, hng, Nat.min_self]
  have k4 : ∀ i < 9, i ≠ 5 → WordAt st4.data.dmem (fr m0 (320 + 8 * i)) 8 ((formWords n cf cap' pf' f.prods.length (f.constant + g.constant)).getD i 0).toNat := fun i hi h5 ↦
    f4.word (by interval_cases i <;> first | rfl | exact absurd rfl h5) (by omega) (F3 i hi)
  rw [← hl] at a4 a5
  refine cont st4 σ4 cap' pf' h4 hk4 a1 a2 a3 a4 (frWords_nine (k4 0 (by omega) (by omega)) (k4 1 (by omega) (by omega)) (k4 2 (by omega) (by omega)) (k4 3 (by omega) (by omega)) (k4 4 (by omega) (by omega)) a5 (k4 6 (by omega) (by omega)) (k4 7 (by omega) (by omega)) (k4 8 (by omega) (by omega)))
    ⟨?_, ?_, by rw [hl]; exact hfit, hcap, DF.cptr, hptr⟩ ((f1.trans (A.frame.trans (f2.trans (f3.trans f4)))).mono rfl) (fun d hd q hq ↦ ?_) re4
  · refine ProverAsm.Bus.X64.Sret.esAt_congr E2 fun i hi ↦ ?_
    rw [hc] at hi
    exact (o4 (cf, 24 * n) List.mem_cons_self _ (inRange_lt' hi)).trans (o3 (cf, 24 * n) List.mem_cons_self _ (inRange_lt' hi))
  · exact prods_keep P3 (hl.le.trans hfit) fun d hd ↦ o4 d (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
  · have hd' : d ∈ prodBlock pf cap ++ ((cg, 24 * n) :: (prodBlock pg g.prods.length ++ rest)) := List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hd))
    exact (o4 d (List.mem_append_right _ hd) q hq).trans ((o3 d (List.mem_cons_of_mem _ (List.mem_append_right _ hd)) q hq).trans ((o2 d (List.mem_append_right _ (List.mem_append_right _ hd)) q hq).trans
      (same1 d (List.mem_cons_of_mem _ hd') (fun e ↦ nd1 (e ▸ hd')) q hq)))

#guard_axioms add_form

end

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
