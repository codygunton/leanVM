module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Store
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The loop over the six tables

`Done`: the inputs of the first `t` tables are in the array, their buffers held (`inputBlocks`). `turn`: one table. `loop`: from the head of the loop to the free of the powers.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.RawVec
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Bus.TableInputs
open ProverAsm.Model.Bus.Balance (BusForm)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4000

@[expose] public section

/-- Where an input's buffers are: the capacity of its products, the addresses of its coefficients and of its products. -/
structure Bufs3 where
  cap : Nat
  cp : BitVec 64
  pp : BitVec 64

/-- The blocks of the inputs of the first `t` tables. -/
def inputBlocks (L : LoopIn) (g : Nat → Bufs3) (t : Nat) : List (BitVec 64 × Nat) := (List.range t).flatMap fun j ↦ formBlocks (g j).cp (L.wid j) (g j).pp (g j).cap

/-- **The inputs of the first `t` tables** are in the array at `arr`. -/
def Done (L : LoopIn) (arr : BitVec 64) (g : Nat → Bufs3) (t : Nat) (d : DataMem) : Prop := ∀ j < t, EntryAt d arr L j (g j).cap (g j).cp (g j).pp (L.sum j 2) ∧ FormData d (g j).cap (g j).cp (g j).pp (L.sum j 2)

/-- The contracts of the library and of `scaled` that the loop uses. -/
structure Libs [Host] (rt : Runtime) (Sr : Nat) : Prop where
  free : FreeSpec rt Sr
  copy : MemcpySpec rt Sr
  grow : Runtime.ReserveStopFor Runtime.AllocAbort coreReserveSym 40 8 rt Sr
  scaled : ScaledSpec rt Sr

end

public section

theorem inputBlocks_succ (L : LoopIn) (g : Nat → Bufs3) (t : Nat) : inputBlocks L g (t + 1) = inputBlocks L g t ++ formBlocks (g t).cp (L.wid t) (g t).pp (g t).cap := by
  unfold inputBlocks
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem inputBlocks_congr {L : LoopIn} {g g' : Nat → Bufs3} {t : Nat} (h : ∀ j < t, g' j = g j) : inputBlocks L g' t = inputBlocks L g t := by
  unfold inputBlocks
  exact List.flatMap_congr fun j hj ↦ by rw [h j (List.mem_range.mp hj)]

theorem EntryAt.keep {d d' : DataMem} {arr cp pp : BitVec 64} {L : LoopIn} {t cap : Nat} {f : BusForm} (h : EntryAt d arr L t cap cp pp f) (hs : ∀ i, 96 * t ≤ i → i < 96 * t + 96 → d'.get? (arr + BitVec.ofNat 64 i) = d.get? (arr + BitVec.ofNat 64 i)) :
    EntryAt d' arr L t cap cp pp f := by
  have key : ∀ {o v : Nat}, o + 8 ≤ 96 → WordAt d (arr + BitVec.ofNat 64 (96 * t + o)) 8 v → WordAt d' (arr + BitVec.ofNat 64 (96 * t + o)) 8 v := fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (by omega) (by omega)
  exact ⟨fun i hi ↦ key (by omega) (h.words i hi), key (by omega) h.slice, key (by omega) h.wid, key (by omega) h.tau⟩

theorem sum_size {L : LoopIn} (N : Nums L) {t : Nat} (ht : t < 6) : ∀ n < 3, (L.sum t n).coeffs.size = L.wid t ∧ (L.sum t n).prods.length ≤ (n + 1) * 2 ^ 20
  | 0, _ => ⟨Array.size_map.trans (N.size 0 (by omega) t ht).1, by have := (N.size 0 (by omega) t ht).2; rw [Nat.zero_add, Nat.one_mul]; exact (List.length_map _).le.trans this⟩
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := sum_size N ht n (by omega)
    obtain ⟨h3, h4⟩ := N.size (n + 1) hn t ht
    refine ⟨?_, ?_⟩
    · show (Array.zipWith _ _ (Array.map _ _)).size = _
      rw [Array.size_zipWith, Array.size_map, h1, h3, Nat.min_self]
    · show (_ ++ List.map _ _).length ≤ _
      rw [List.length_append, List.length_map]
      omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {base : List (BitVec 64 × Nat)} {k t : Nat} {s0 st : MachineState} {R : MachineState → Prop} {L : LoopIn} {arr : BitVec 64} {g : Nat → Bufs3}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **One table.** -/
theorem turn (X : Libs rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k) (Ro : ScaledRo S σ T pool wp tb cell sc blocks rw m0) (N : Nums L)
    (stop : ∀ l ∈ [scaledLabel, coreReserveSym], ∀ c st', Reaches s0 c → c.pc = Kraken.label! l → Reaches c st' → Runtime.AllocAbort st' → R st')
    (ht : t < 6) (hpc : st.pc = Host.addrOf (k + 4935)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' ((arr, 576) :: (inputBlocks L g t ++ base)) st.data) (hs : Reaches s0 st) (Z : Src m0 base L st.data.dmem)
    (w80 : WordAt st.data.dmem (fr m0 80) 8 arr.toNat) (D : Done L arr g t st.data.dmem)
    (r1 : reg st.data .rbx = L.spans) (r2 : reg st.data .rdi = L.pow) (r3 : reg st.data .r13 = fr m0 1344) (r4 : reg st.data .r12 = fr m0 848) (r5 : reg st.data .r15 = BitVec.ofNat 64 t)
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (g' : Nat → Bufs3), st'.pc = Host.addrOf (k + if t = 5 then 5274 else 4935) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' ((arr, 576) :: (inputBlocks L g' (t + 1) ++ base)) st'.data →
      Done L arr g' (t + 1) st'.data.dmem → (t = 5 → reg st'.data .r14 = arr) → (t ≠ 5 → reg st'.data .r15 = BitVec.ofNat 64 (t + 1)) →
      reg st'.data .rbx = L.spans → reg st'.data .rdi = L.pow → reg st'.data .r13 = fr m0 1344 → reg st'.data .r12 = fr m0 848 → FrSame m0 loopW st.data.dmem st'.data.dmem → OwnSame base st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let O : List (BitVec 64 × Nat) := (arr, 576) :: (inputBlocks L g t ++ base)
  have sb : ∀ b ∈ base, b ∈ O := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)
  have wrap : ∀ b ∈ base, NoWrap b.1 b.2 := fun b hb ↦ (own_live h (sb b hb)).2.1
  have hsz0 := sum_size N ht 0 (by omega)
  have hsz1 := sum_size N ht 1 (by omega)
  have hsz2 := sum_size N ht 2 (by omega)
  have n1 := N.pos t ht
  have n2 := N.span t ht
  have n3 := N.cols
  have q1 := N.size 1 (by omega) t ht
  have q2 := N.size 2 (by omega) t ht
  have e0 : (L.sum t 0).prods.length = (L.form 0 t).prods.length := List.length_map _
  have e1 : (scaledForm (L.form 1 t) (L.w 1)).prods.length = (L.form 1 t).prods.length := List.length_map _
  have e2 : (scaledForm (L.form 2 t) (L.w 2)).prods.length = (L.form 2 t).prods.length := List.length_map _
  have z1 : (scaledForm (L.form 1 t) (L.w 1)).coeffs.size = L.wid t := Array.size_map.trans q1.1
  have z2 : (scaledForm (L.form 2 t) (L.w 2)).coeffs.size = L.wid t := Array.size_map.trans q2.1
  have few1 : (L.sum t 0).prods.length + (scaledForm (L.form 1 t) (L.w 1)).prods.length < 2 ^ 52 := by rw [e1]; omega
  have few2 : (L.sum t 1).prods.length + (scaledForm (L.form 2 t) (L.w 2)).prods.length < 2 ^ 52 := by rw [e2]; omega
  have sS := stop scaledLabel (by simp)
  have sG := stop coreReserveSym (by simp)
  have fdk : ∀ {d d' : DataMem} {cap : Nat} {cp pp : BitVec 64} {f : BusForm}, FormData d cap cp pp f → f.coeffs.size = L.wid t → OwnSame (formBlocks cp (L.wid t) pp cap) d d' → FormData d' cap cp pp f := fun hD hz hs ↦ hD.keep (by rw [hz]; exact hs)
  refine first_form H X.scaled hSr hpl Ro N sS ht hpc h hs sb Z r1 r2 r3 r4 r5 fun st1 σ1 c0 p0 h1 hk1 a1 a2 a3 a4 a5 a6 F1 D1 f1 o1 re1 ↦ ?_
  rw [← e0] at hk1 F1 D1
  have sb1 : ∀ b ∈ base, b ∈ formBlocks c0 (L.wid t) p0 (L.sum t 0).prods.length ++ O := fun b hb ↦ List.mem_append_right _ (sb b hb)
  have Z1 := Z.keep f1 (fun b hb ↦ o1 b (sb b hb)) wrap
  refine second_form H X.scaled hSr hpl Ro N sS ht h1 hk1 re1 sb1 Z1 a1 a2 a3 a4 a5 a6 F1 fun st2 σ2 c1 p1 h2 hk2 b1 b2 F2 w1 w2 G2 E2 f2 o2 re2 ↦ ?_
  rw [← e1] at hk2 G2 E2
  have pm2 := List.perm_append_comm_assoc (formBlocks c1 (L.wid t) p1 (scaledForm (L.form 1 t) (L.w 1)).prods.length) (formBlocks c0 (L.wid t) p0 (L.sum t 0).prods.length) O
  replace hk2 := hk2.sub (fun b hb ↦ pm2.mem_iff.mpr hb) (pm2.nodup_iff.mp (own_nodup hk2))
  have D2 := fdk D1 hsz0.1 fun b hb ↦ o2 b (List.mem_append_left _ hb)
  have Z2 := Z1.keep f2 (fun b hb ↦ o2 b (sb1 b hb)) wrap
  refine add_form H (b := false) X.free X.copy X.grow hSr hpl sG h2 hk2 re2 b1 b2 (fun h ↦ absurd h (by decide)) hsz0.1 z1 n1 (by omega) few1 F2 G2 D2 E2 fun st3 σ3 cap3 p3 h3 hk3 d1 d2 d3 d4 F3 D3 f3 o3 re3 ↦ ?_
  have Z3 := Z2.keep (f3.mono rfl) (fun b hb ↦ o3 b (sb b hb)) wrap
  have sb3 : ∀ b ∈ base, b ∈ formBlocks c0 (L.wid t) p3 cap3 ++ O := fun b hb ↦ List.mem_append_right _ (sb b hb)
  refine third_form H X.scaled hSr hpl Ro N sS ht h3 hk3 re3 sb3 Z3 d3 d1 (d4 rfl) d2 fun st4 σ4 c2 p2 h4 hk4 i1 i2 i3 G4 E4 f4 o4 re4 ↦ ?_
  rw [← e2] at hk4 G4 E4
  have pm4 := List.perm_append_comm_assoc (formBlocks c2 (L.wid t) p2 (scaledForm (L.form 2 t) (L.w 2)).prods.length) (formBlocks c0 (L.wid t) p3 cap3) O
  replace hk4 := hk4.sub (fun b hb ↦ pm4.mem_iff.mpr hb) (pm4.nodup_iff.mp (own_nodup hk4))
  have D4 := fdk D3 hsz1.1 fun b hb ↦ o4 b (List.mem_append_left _ hb)
  have F4 := F3.keep f4 rfl (by show 320 + 72 ≤ 2888; omega)
  have Z4 := Z3.keep (f4.mono rfl) (fun b hb ↦ o4 b (sb3 b hb)) wrap
  refine add_form H (b := true) X.free X.copy X.grow hSr hpl sG h4 hk4 re4 i1 i2 (fun _ ↦ i3) hsz1.1 z2 n1 (by omega) few2 F4 G4 D4 E4 fun st5 σ5 cap5 p5 h5 hk5 j1 j2 j3 _ F5 D5 f5 o5 re5 ↦ ?_
  have Z5 := Z4.keep (f5.mono rfl) (fun b hb ↦ o5 b (sb b hb)) wrap
  have f35 : FrSame m0 [(112, 120), (192, 200), (344, 392), (816, 824), (848, 872), (1344, 1416), (1680, 1696)] st2.data.dmem st5.data.dmem := (f3.trans (f4.trans f5)).mono rfl
  have f05 : FrSame m0 loopW st.data.dmem st5.data.dmem := (f1.trans (f2.trans f35)).mono rfl
  have o05 : OwnSame O st.data.dmem st5.data.dmem := fun b hb q hq ↦ (o5 b hb q hq).trans ((o4 b (List.mem_append_right _ hb) q hq).trans ((o3 b hb q hq).trans ((o2 b (List.mem_append_right _ hb) q hq).trans (o1 b hb q hq))))
  have ma : (arr, 576) ∈ formBlocks c0 (L.wid t) p5 cap5 ++ O := List.mem_append_right _ List.mem_cons_self
  refine store H hpl ht h5 hk5 re5 Z5 ma (f05.word rfl (by omega) w80) j3 j1 j2 F5 (f35.word rfl (by omega) w1) (f35.word rfl (by omega) w2) fun st6 h6 hk6 l1 l2 l3 l4 l5 l6 EN f6 o6 o7 re6 ↦ ?_
  have nd := own_nodup hk6
  obtain ⟨-, ndO, ndx⟩ := List.nodup_append.mp nd
  obtain ⟨ndO, -⟩ := List.nodup_cons.mp ndO
  let g' : Nat → Bufs3 := fun j ↦ if j = t then ⟨cap5, c0, p5⟩ else g j
  have g1 : ∀ j < t, g' j = g j := fun j hj ↦ ite_eq_right (by omega)
  have g2 : g' t = ⟨cap5, c0, p5⟩ := ite_eq_left rfl
  have hin : inputBlocks L g' (t + 1) = inputBlocks L g t ++ formBlocks c0 (L.wid t) p5 cap5 := by rw [inputBlocks_succ, inputBlocks_congr g1, g2]
  have pm6 : (formBlocks c0 (L.wid t) p5 cap5 ++ O).Perm ((arr, 576) :: (inputBlocks L g' (t + 1) ++ base)) := by
    rw [hin]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  refine cont st6 σ5 g' h6 (hk6.sub (fun b hb ↦ pm6.mem_iff.mpr hb) (pm6.nodup_iff.mp nd)) (fun j hj ↦ ?_) l1 l2 l3 l4 l5 l6 ((f05.trans f6).mono rfl)
    (fun b hb q hq ↦ (o6 b (List.mem_append_right _ (sb b hb)) (fun e ↦ ndO (e ▸ List.mem_append_right _ hb)) q hq).trans (o05 b (sb b hb) q hq)) re6
  by_cases e : j = t
  · subst e
    rw [g2]
    exact ⟨EN, D5.keep fun b hb ↦ by
      have hb : b ∈ formBlocks c0 (L.wid j) p5 cap5 := by rw [← hsz2.1]; exact hb
      exact o6 b (List.mem_append_left _ hb) fun e ↦ ndx b hb _ List.mem_cons_self e⟩
  · have hj : j < t := by omega
    obtain ⟨Ej, Dj⟩ := D j hj
    rw [g1 j hj]
    refine ⟨Ej.keep fun i hi hi' ↦ (o7 i (by omega) (.inl (by omega))).trans (o05 (arr, 576) List.mem_cons_self _ (inRange_lt' (by simp only; omega))), Dj.keep fun b hb q hq ↦ ?_⟩
    have hb : b ∈ inputBlocks L g t := List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by rw [← (sum_size N (show j < 6 by omega) 2 (by omega)).1]; exact hb⟩
    exact (o6 b (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))) (fun e ↦ ndO (e ▸ List.mem_append_left _ hb)) q hq).trans (o05 b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) q hq)

/-- **The loop**: from the head with `t` tables done to the free of the powers. -/
theorem loop (X : Libs rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k) (Ro : ScaledRo S σ T pool wp tb cell sc blocks rw m0) (N : Nums L)
    (stop : ∀ l ∈ [scaledLabel, coreReserveSym], ∀ c st', Reaches s0 c → c.pc = Kraken.label! l → Reaches c st' → Runtime.AllocAbort st' → R st') {d0 : DataMem}
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (g' : Nat → Bufs3), st'.pc = Host.addrOf (k + 5274) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' ((arr, 576) :: (inputBlocks L g' 6 ++ base)) st'.data →
      Done L arr g' 6 st'.data.dmem → reg st'.data .r14 = arr → reg st'.data .rbx = L.spans → reg st'.data .rdi = L.pow → FrSame m0 loopW d0 st'.data.dmem → OwnSame base d0 st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (f t : Nat) (g : Nat → Bufs3) (σ' : RtState) (st : MachineState), t + f = 5 → st.pc = Host.addrOf (k + 4935) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' ((arr, 576) :: (inputBlocks L g t ++ base)) st.data → Reaches s0 st →
      Src m0 base L st.data.dmem → WordAt st.data.dmem (fr m0 80) 8 arr.toNat → Done L arr g t st.data.dmem → reg st.data .rbx = L.spans → reg st.data .rdi = L.pow → reg st.data .r13 = fr m0 1344 → reg st.data .r12 = fr m0 848 → reg st.data .r15 = BitVec.ofNat 64 t →
      FrSame m0 loopW d0 st.data.dmem → OwnSame base d0 st.data.dmem → Eventually (step1 Host.exe) R st
  | 0, t, g, σ', st, e, hpc, h, hs, Z, w, D, r1, r2, r3, r4, r5, hf, ho => turn H X hSr hpl Ro N stop (by omega) hpc h hs Z w D r1 r2 r3 r4 r5 fun st' σ'' g' h1 h2 h3 h4 _ h6 h7 _ _ h10 h11 h12 ↦ by
      obtain rfl : t = 5 := by omega
      exact cont st' σ'' g' h1 h2 h3 (h4 rfl) h6 h7 ((hf.trans h10).mono rfl) (fun b hb q hq ↦ (h11 b hb q hq).trans (ho b hb q hq)) h12
  | f + 1, t, g, σ', st, e, hpc, h, hs, Z, w, D, r1, r2, r3, r4, r5, hf, ho => turn H X hSr hpl Ro N stop (by omega) hpc h hs Z w D r1 r2 r3 r4 r5 fun st' σ'' g' h1 h2 h3 _ h5 h6 h7 h8 h9 h10 h11 h12 ↦ by
      have ht : t ≠ 5 := by omega
      rw [ite_eq_right ht] at h1
      exact loop X hSr hpl Ro N stop cont f (t + 1) g' σ'' st' (by omega) h1 h2 h12 (Z.keep h10 h11 fun b hb ↦ (own_live h (List.mem_cons_of_mem _ (List.mem_append_right _ hb))).2.1) (h10.word rfl (by omega) w) h3 h6 h7 h8 h9 (h5 ht)
        ((hf.trans h10).mono rfl) fun b hb q hq ↦ (h11 b hb q hq).trans (ho b hb q hq)

end

#guard_axioms turn
#guard_axioms loop

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
