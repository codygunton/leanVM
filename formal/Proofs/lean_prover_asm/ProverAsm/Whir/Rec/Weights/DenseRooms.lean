module

public import ProverAsm.Whir.Rec.Weights.DenseLow
public import ProverAsm.Whir.Rec.Weights.DenseRoomWalks
import all ProverAsm.Whir.Rec.Weights.DenseRoomWalks
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the rooms of the high tensors, of the normalization and of the tensor (x86-64)

From directive 4797 to directive 5199 the code makes three buffers, or it ends at a refused allocation: `room_high` (to 5070), `room_sks` (to 5153), `room_tens` (to 5199).
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

def highL : List (Nat × Nat) := [(256, 280), (440, 448)]
def sksL : List (Nat × Nat) := [(72, 80), (136, 160), (360, 368)]
def tensL : List (Nat × Nat) := [(288, 312), (520, 536), (656, 664), (720, 728)]

/-- The words of the high tensors' buffer. -/
def highN (mu q : Nat) : Nat := q * 2 ^ (mu - mu / 2)

end

public section

theorem site_high : (4820, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel
theorem site_sks : (5088, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel
theorem site_tens : (5166, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem highN_le {mu q : Nat} (h : mu < 31) (h0 : 0 < q) (hq : q ≤ 1000) : 0 < highN mu q ∧ highN mu q ≤ 1000 * 32768 :=
  ⟨Nat.mul_pos h0 (Nat.two_pow_pos _), Nat.mul_le_mul hq (Nat.pow_le_pow_right (n := 2) (by decide) (show mu - mu / 2 ≤ 15 by omega))⟩

variable [Host] {rt : Runtime} {S Sr Sm : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState}

set_option maxHeartbeats 800000 in
/-- **The high tensors' room**, from directive 4797 to 5070. -/
theorem room_high (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {mu q : Nat} (hmu : mu < 31)
    (hq0 : 0 < q) (hq : q ≤ 1000) {P : Nat} {lp : BitVec 64} (hP : P < 2 ^ 64) (w16 : FrWord m0 16 (2 ^ 63 - 8) st.data) (w160 : FrWord m0 160 mu st.data) (w168 : FrWord m0 168 q st.data)
    (rbp : reg st.data .rbp = BitVec.ofNat 64 P) (r14 : reg st.data .r14 = lp) (r13 : reg st.data .r13 = BitVec.ofNat 64 P) (r15 : reg st.data .r15 = BitVec.ofNat 64 (mu / 2))
    (hpc : st.pc = Host.addrOf (k + 4797)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' p, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' lines' ((p, 8 * highN mu q) :: own) highL st'.data → st'.pc = Host.addrOf (k + 5070) → reg st'.data .rax = p → p ≠ 0 → p.toNat % 8 = 0 →
      reg st'.data .r12 = BitVec.ofNat 64 (highN mu q) → FrWord m0 256 P st'.data → FrWord m0 264 lp.toNat st'.data → FrWord m0 272 P st'.data → FrWord m0 440 (mu - mu / 2) st'.data → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨hQ0, hQm⟩ := highN_le hmu hq0 hq
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = highN mu q := ⟨_, rfl⟩
  rw [← hQ] at hQ0 hQm cont
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 P, lp, BitVec.ofNat 64 P, BitVec.ofNat 64 (mu / 2), BitVec.ofNat 64 mu, BitVec.ofNat 64 q, BitVec.ofNat 64 (2 ^ 63 - 8)]
  have hA : WideAt m0 recFrame [] atHi g := rfl
  have eh := high_word mu hmu
  have eQ : BinOp.apply .shl .W64 (BitVec.ofNat 64 q) (BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 mu)) (BitVec.ofNat 64 (mu / 2))) 63#64) = BitVec.ofNat 64 Q := by
    rw [eh, shl_nat _ (by omega), hQ]; rfl
  have eQ8 := congrArg (fun x ↦ BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) eQ
  rw [mulN] at eQ8
  refine seg_walk H hS hp hk wHi hA (extra_nil _) hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun s1 hl1 _ ↦ ?_, fun s1 hl1 _ ↦ ?_, fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atHi, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rbp)
    · exact .inr (.inr r14)
    · exact .inr (.inr r13)
    · exact .inr (.inr r15)
  · simp only [atHi, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w160⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w168⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w16⟩⟩
  · exact (no_over hl1.2.1.1 (no_above (y := 2 ^ 63 - 8) eQ8 rfl (by omega) (by decide)) (no_above (y := 2305843009213693951) eQ rfl (by omega) (by decide))).elim
  · have h := congrArg BitVec.toNat (eQ8.symm.trans ((and_same _).symm.trans ((is_eq hl1.2.1.1).mpr rfl)))
    rw [nat64 (by omega)] at h
    exact absurd (show Q * 8 = 0 from h) (by omega)
  obtain ⟨hM1, -⟩ := seg_leaf (own1 := own) H hAr hS hk hA (extra_nil _) (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8), (0, 264, 288), (0, 448, 456)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have hM1 := hM1.norm (L' := highL) (by decide)
  have g1 : ∀ {o : Nat} {v : Sym} {x : Nat}, x < 2 ^ 64 → hasWord atHi wHi.S2 0 (o + 8) v = true → v.eval (atHi.envAt k g st.data) = BitVec.ofNat 64 x → FrWord m0 o x s1.data := fun hx h e ↦ by
    have := wide_fr hA hl1 h
    rwa [e, nat64 hx] at this
  have rg1 : ∀ r {v : Sym}, wHi.S2.reg r = some v → reg s1.data r = v.eval (atHi.envAt k g st.data) := fun r v h ↦ hl1.1.regs r v h
  have f256 : FrWord m0 256 P s1.data := g1 hP (v := .var 18) (by decide +kernel) rfl
  have f264 : FrWord m0 264 lp.toNat s1.data := wide_fr hA hl1 (v := .var 19) (by decide +kernel)
  have f272 : FrWord m0 272 P s1.data := g1 hP (v := .var 20) (by decide +kernel) rfl
  have f440 : FrWord m0 440 (mu - mu / 2) s1.data := g1 (by omega) (v := .bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 22)) (.var 21)) (.lit 63)) (by decide +kernel) eh
  have hdi1 : reg s1.data .rdi = BitVec.ofNat 64 (Q * 8) := (rg1 .rdi rfl).trans eQ8
  refine alloc_mid halloc H hAr hSr site_high (Mid.start hM1.kept) hl1.2.2.1 hl1.2.2.2 hr1 (n := 8 * Q) (by omega) (by rw [hdi1, nat64 (by omega), Nat.mul_comm]) (rg1 .rsi (v := .lit 8) rfl)
    (fun s2 σ2 hM2 hpc2 h0 hR hsv2 hr2 hstop ↦ ?_) fun s2 σ2 hM2 hpc2 h0 h8 hno2 hsv2 hr2 ↦ ?_
  all_goals
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, BitVec.ofNat 64 Q]
    have hA2 : WideAt m0 recFrame [] atHa g2 := rfl
    refine seg_walk H hS hp hM2.kept wHa hA2 (extra_nil _) hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ (.refl s2) ⟨fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 hr3 ↦ ?_, trivial⟩
    · simp only [atHa, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rfl)
      · exact .inr (.inr ((hsv2 .r12 rfl).trans ((rg1 .r12 rfl).trans eQ)))
  · exact (rax_not hl3.2.1.1 h0).elim
  · -- The allocation was refused.
    obtain ⟨hMr, -⟩ := seg_leaf (own1 := own) H hAr hS hM2.kept hA2 (extra_nil _) (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    refine refused_at H hS hp hMr.kept wX2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun p hp' ↦ ?_) rfl hl3.2.2 hr3 (by assumption) fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
    simp only [atX2, List.mem_cons, List.not_mem_nil, or_false] at hp'
    exact hp'.imp_right fun h ↦ ⟨8, by rw [h], by rw [h]; exact (hl3.1.regs .r14 (.reg .r14) rfl).trans ((hsv2 .r14 rfl).trans (rg1 .r14 (v := .lit 8) rfl))⟩
  swap
  · exact (h0 (rax_is hl3.2.1.1)).elim
  obtain ⟨hM3, -⟩ := seg_leaf (own1 := own) H hAr hS hM2.kept hA2 (extra_nil _) (hM2.sub) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
  have hM3 := (hM2.trans_keep hM3).norm (L' := []) (by decide)
  exact cont s3 σ2 _ ((hM1.trans hM3).norm (by decide)) hl3.2.2 (hl3.1.regs .rax (.var 18) rfl) h0 h8 (hl3.1.regs .r12 (.var 19) rfl) (hM3.word f256 (by decide) (by decide)) (hM3.word f264 (by decide) (by decide))
    (hM3.word f272 (by decide) (by decide)) (hM3.word f440 (by decide) (by decide)) (hr2.trans hr3)

set_option maxHeartbeats 800000 in
/-- **The normalization's room**, from directive 5070 to 5153. -/
theorem room_sks (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hms : MemsetSpec rt Sm) (hSr : Sr + (recFrame + 8) ≤ S) (hSm : Sm + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {mu Q : Nat} (hmu0 : 0 < mu)
    (hmu : mu < 31) (hQ : Q < 2 ^ 64) {hp' : BitVec 64} (w16 : FrWord m0 16 (2 ^ 63 - 8) st.data) (w160 : FrWord m0 160 mu st.data) (w552 : FrWord m0 552 (mu / 2) st.data)
    (rax : reg st.data .rax = hp') (r12 : reg st.data .r12 = BitVec.ofNat 64 Q)
    (hpc : st.pc = Host.addrOf (k + 5070)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' p, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' lines' ((p, 8 * mu) :: own) sksL st'.data → st'.pc = Host.addrOf (k + 5153) → p ≠ 0 → p.toNat % 8 = 0 →
      reg st'.data .r15 = BitVec.ofNat 64 (mu / 2) → FrWord m0 136 Q st'.data → FrWord m0 144 hp'.toNat st'.data → FrWord m0 152 0 st'.data → FrWord m0 360 mu st'.data → FrWord m0 72 p.toNat st'.data → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [hp', BitVec.ofNat 64 Q, BitVec.ofNat 64 mu, BitVec.ofNat 64 (2 ^ 63 - 8)]
  have hA : WideAt m0 recFrame [] atHr g := rfl
  have e8 : BinOp.apply .mul .W64 (BitVec.ofNat 64 mu) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (mu * 8) := mulN _ _
  refine seg_walk H hS hp hk wHr hA (extra_nil _) hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun s1 hl1 _ ↦ ?_, fun s1 hl1 _ ↦ ?_, fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atHr, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · exact .inr (.inr r12)
  · simp only [atHr, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w160⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w16⟩⟩
  · exact (no_over hl1.2.1.1 (no_above (y := 2 ^ 63 - 8) e8 rfl (by omega) (by decide)) (no_above (x := mu) (y := 2305843009213693951) rfl rfl (by omega) (by decide))).elim
  · have h := congrArg BitVec.toNat (e8.symm.trans ((and_same _).symm.trans ((is_eq hl1.2.1.1).mpr rfl)))
    rw [nat64 (by omega)] at h
    exact absurd (show mu * 8 = 0 from h) (by omega)
  obtain ⟨hM1, -⟩ := seg_leaf (own1 := own) H hAr hS hk hA (extra_nil _) (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8), (0, 144, 168)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have hM1 := hM1.norm (L' := [(136, 160)]) (by decide)
  have g1 : ∀ {o : Nat} {v : Sym} {x : Nat}, x < 2 ^ 64 → hasWord atHr wHr.S2 0 (o + 8) v = true → v.eval (atHr.envAt k g st.data) = BitVec.ofNat 64 x → FrWord m0 o x s1.data := fun hx h e ↦ by
    have := wide_fr hA hl1 h
    rwa [e, nat64 hx] at this
  have rg1 : ∀ r {v : Sym}, wHr.S2.reg r = some v → reg s1.data r = v.eval (atHr.envAt k g st.data) := fun r v h ↦ hl1.1.regs r v h
  have f136 : FrWord m0 136 Q s1.data := g1 hQ (v := .var 19) (by decide +kernel) rfl
  have f144 : FrWord m0 144 hp'.toNat s1.data := wide_fr hA hl1 (v := .var 18) (by decide +kernel)
  have f152 : FrWord m0 152 0 s1.data := g1 (by decide) (v := .lit 0) (by decide +kernel) rfl
  have f160 := hM1.word w160 (by decide) (by decide)
  have f552 := hM1.word w552 (by decide) (by decide)
  have hdi1 : reg s1.data .rdi = BitVec.ofNat 64 (mu * 8) := (rg1 .rdi rfl).trans e8
  refine alloc_mid halloc H hAr hSr site_sks (Mid.start hM1.kept) hl1.2.2.1 hl1.2.2.2 hr1 (n := 8 * mu) (by omega) (by rw [hdi1, nat64 (by omega), Nat.mul_comm]) (rg1 .rsi (v := .lit 8) rfl)
    (fun s2 σ2 hM2 hpc2 h0 hR hsv2 hr2 hstop ↦ ?_) fun s2 σ2 hM2 hpc2 h0 h8 hno2 hsv2 hr2 ↦ ?_
  all_goals
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, 0, BitVec.ofNat 64 mu]
    have hA2 : WideAt m0 recFrame [] atSa g2 := rfl
    refine seg_walk H hS hp hM2.kept wSa hA2 (extra_nil _) hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ (.refl s2) ⟨fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 hr3 ↦ ?_, trivial⟩
    · simp only [atSa, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rfl)
    · simp only [atSa, List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'
      exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM2.word f160 (by decide) (by decide))⟩⟩
  · exact (rax_not hl3.2.1.1 h0).elim
  · -- The allocation was refused.
    obtain ⟨hMr, -⟩ := seg_leaf (own1 := own) H hAr hS hM2.kept hA2 (extra_nil _) (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 80, 88), (0, 368, 376)]) (by decide +kernel) fun p hp' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
    refine refused_at H hS hp hMr.kept wX3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun p hp' ↦ ?_) rfl hl3.2.2 hr3 (by assumption) fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
    simp only [atX3, List.mem_cons, List.not_mem_nil, or_false] at hp'
    exact hp'.imp_right fun h ↦ ⟨8, by rw [h], by rw [h]; exact (hl3.1.regs .r14 (.reg .r14) rfl).trans ((hsv2 .r14 rfl).trans (rg1 .r14 (v := .lit 8) rfl))⟩
  swap
  · exact (h0 (rax_is hl3.2.1.1)).elim
  obtain ⟨hM3, -⟩ := seg_leaf (own1 := own) H hAr hS hM2.kept hA2 (extra_nil _) (hM2.sub) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 80, 88), (0, 368, 376)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have hM3 := (hM2.trans_keep hM3).norm (L' := [(72, 80), (360, 368)]) (by decide)
  set np := reg s2.data .rax with hnp
  have hc2 : (np, 8 * mu) ∈ (np, 8 * mu) :: own := List.mem_cons_self
  have f72 : FrWord m0 72 np.toNat s3.data := wide_fr hA2 hl3 (v := .var 18) (by decide +kernel)
  have f360 : FrWord m0 360 mu s3.data := by
    have := wide_fr hA2 hl3 (o := 360) (v := .var 20) (by decide +kernel)
    rwa [show ((Sym.var 20).eval (atSa.envAt k g2 s2.data)).toNat = mu from nat64 (by omega)] at this
  have rbx3 : reg s3.data .rbx = BitVec.ofNat 64 (mu * 8) := (hl3.1.regs .rbx (.reg .rbx) rfl).trans ((hsv2 .rbx rfl).trans ((rg1 .rbx rfl).trans e8))
  have up3 : ∀ {o x : Nat}, clear [(72, 80), (360, 368)] o = true → o + 8 ≤ frN → FrWord m0 o x s1.data → FrWord m0 o x s3.data := fun h h' hw ↦ hM3.word hw h h'
  -- The end of both ways.
  have fin : ∀ {s4 : MachineState}, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 s3.data.dmem own recFrame σ2 lines' ((np, 8 * mu) :: own) [] s4.data → s4.pc = Host.addrOf (k + 5153) →
      reg s4.data .r15 = BitVec.ofNat 64 (mu / 2) → Reaches s0 s4 → Eventually (step1 Host.exe) R s4 := fun hM4 hpc4 h15 hr4 ↦
    cont _ σ2 np ((hM1.trans (hM3.trans_keep hM4)).norm (by decide)) hpc4 h0 h8 h15 (hM4.word (up3 (by decide) (by decide) f136) (by decide) (by decide)) (hM4.word (up3 (by decide) (by decide) f144) (by decide) (by decide))
      (hM4.word (up3 (by decide) (by decide) f152) (by decide) (by decide)) (hM4.word f360 (by decide) (by decide)) (hM4.word f72 (by decide) (by decide)) hr4
  have hM3s : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 s3.data.dmem own recFrame σ2 lines' ((np, 8 * mu) :: own) [] s3.data := (Mid.start hM3.kept).less fun _ h ↦ List.mem_cons_of_mem _ h
  have w160' := up3 (by decide) (by decide) f160
  have w552' := up3 (by decide) (by decide) f552
  obtain ⟨hEg, hgw⟩ := got_region H hM3.kept (l := "memset") (by decide)
  let g3 := gv s3.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "memset", BitVec.ofNat 64 (mu * 8), BitVec.ofNat 64 mu, np]
  have hA3 : WideAt m0 recFrame [(gotAddr "memset", 8)] atSz g3 := rfl
  refine seg_walk H hS hp hM3.kept wSz hA3 hEg hl3.2.2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ (hr2.trans hr3) ⟨fun s4 hl4 hr4 ↦ ?_, fun s4 hl4 hr4 ↦ ?_, trivial⟩
  · simp only [atSz, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rbx3)
  · simp only [atSz, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w160'⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, f72⟩⟩
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · -- One variable: one word.
    obtain ⟨hM4, -⟩ := seg_leaf (own1 := own) H hAr hS hM3s.kept hA3 hEg (hM3s.sub) hl4 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    have hM4 := (hM3s.trans_keep hM4).norm (L' := []) (by decide)
    have hEo := extra_one H hM4.kept hc2 (o := 0) (n := 8) (by decide) (by show 0 + 8 ≤ 8 * mu; omega)
    have hp1 := part H hM4.kept hc2 (o := 0) (n := 8) (by show 0 + 8 ≤ 8 * mu; omega)
    let g5 := gv s4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [off np 0, 0, BitVec.ofNat 64 mu, BitVec.ofNat 64 (mu / 2)]
    have hA5 : WideAt m0 recFrame [(off np 0, 8)] atSo g5 := rfl
    refine seg_walk H hS hp hM4.kept wSo hA5 hEo hl4.2.2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr4 ⟨fun s5 hl5 hr5 ↦ ?_, fun s5 hl5 hr5 ↦ ?_, trivial⟩
    · obtain rfl := List.mem_singleton.mp hp'
      exact .inl rfl
    · simp only [atSo, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM4.word w160' (by decide) (by decide))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, (by rw [show (Sym.ptr 1 0).eval (atSo.envAt k g5 s4.data) = off np 0 + BitVec.ofInt 64 0 from rfl, ofInt0, off, BitVec.add_zero]; exact hM4.word f72 (by decide) (by decide))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM4.word w552' (by decide) (by decide))⟩⟩
    · have h := congrArg BitVec.toNat ((is_eq hl5.2.1.1).mpr rfl)
      rw [show ((Sym.var 20).eval (atSo.envAt k g5 s4.data)).toNat = mu from nat64 (by omega)] at h
      exact absurd h (Nat.pos_iff_ne_zero.mp hmu0)
    obtain ⟨hM5, -⟩ := seg_leaf (own1 := own) H hAr hS hM4.kept hA5 hEo (hM4.sub) hl5 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(1, 0, 8)]) (by decide +kernel) fun p hp' ↦ by
      obtain rfl := List.mem_singleton.mp hp'
      exact .inr ⟨0, _, rfl, rfl, Nat.le_refl _, _, hc2, hno2, hp1.2.2.1⟩
    exact fin ((hM4.trans_keep hM5).norm (by decide)) hl5.2.2 (hl5.1.regs .r15 (.var 21) rfl) hr5
  -- `memset`.
  obtain ⟨hM4, -⟩ := seg_leaf (own1 := own) H hAr hS hM3s.kept hA3 hEg (hM3s.sub) hl4 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inl ⟨rfl, by decide⟩
  have hM4 := (hM3s.trans_keep hM4).norm (L' := []) (by decide)
  have hmu2 : 2 ≤ mu := by
    have h : CmpOp.apply .ult .W64 (BitVec.ofNat 64 mu) (BitVec.ofNat 64 2) = false := hl4.2.1.1
    rw [ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by decide)] at h
    exact Nat.le_of_not_lt (of_decide_eq_false h)
  have e9 : BinOp.apply .add .W64 (BitVec.ofNat 64 (mu * 8)) 18446744073709551608#64 = BitVec.ofNat 64 (8 * mu - 8) := by
    rw [ProverAsm.Commit.X64.Keep.add_nat]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
  have rg4 : ∀ r {v : Sym}, wSz.S1.reg r = some v → reg s4.data r = v.eval (atSz.envAt k g3 s3.data) := fun r v h ↦ hl4.1.regs r v h
  have hdx4 : reg s4.data .rdx = BitVec.ofNat 64 (8 * mu - 8) := (rg4 .rdx rfl).trans e9
  refine memset_mid hms H hAr hSm hM4 hc2 hno2 (n := 8 * mu - 8) (by show 8 * mu - 8 ≤ 8 * mu; omega) hl4.2.2.1 hr4 (rg4 .rdi (v := .var 21) rfl) (rg4 .rsi (v := .lit 0) rfl) (by rw [hdx4, nat64 (by omega)])
    fun s5 hM5 hpc5 hsv5 _ hr5 ↦ ?_
  have hpc5 := hpc5.trans hl4.2.2.2
  have hEy := extra_one H hM5.kept hc2 (o := 8 * mu - 8) (n := 8) (by decide) (by show 8 * mu - 8 + 8 ≤ 8 * mu; omega)
  have hp1 := part H hM5.kept hc2 (o := 8 * mu - 8) (n := 8) (by show 8 * mu - 8 + 8 ≤ 8 * mu; omega)
  let g5 := gv s5.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (mu * 8), np, BitVec.ofNat 64 (mu / 2), off np (8 * mu - 8)]
  have hA5 : WideAt m0 recFrame [(off np (8 * mu - 8), 8)] atSy g5 := rfl
  refine seg_walk H hS hp hM5.kept wSy hA5 hEy hpc5 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr5 ⟨fun s6 hl6 hr6 ↦ ?_, trivial⟩
  · simp only [atSy, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr ((hsv5 .rbx rfl).trans (rg4 .rbx (v := .var 19) rfl)))
    · exact .inr (.inr ((hsv5 .r14 rfl).trans (rg4 .r14 (v := .var 21) rfl)))
  · simp only [atSy, List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM5.word w552' (by decide) (by decide))⟩⟩
  · simp only [atSy, List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    refine ⟨0, _, rfl, rfl, ?_⟩
    show BinOp.apply .add .W64 18446744073709551608#64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (mu * 8)) np) = off np (8 * mu - 8) + BitVec.ofInt 64 0
    rw [ofInt0, off, ← e9]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_comm _ np, BitVec.add_assoc]
  obtain ⟨hM6, -⟩ := seg_leaf (own1 := own) H hAr hS hM5.kept hA5 hEy (hM5.sub) hl6 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(1, 0, 8)]) (by decide +kernel) fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inr ⟨0, _, rfl, rfl, Nat.le_refl _, _, hc2, hno2, hp1.2.2.1⟩
  exact fin ((hM5.trans_keep hM6).norm (by decide)) hl6.2.2 (hl6.1.regs .r15 (.var 20) rfl) hr6

set_option maxHeartbeats 800000 in
/-- **The tensor's room**, from directive 5153 to 5199. -/
theorem room_tens (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {mu q : Nat} {qp : BitVec 64} (hmu0 : 0 < mu) (hmu : mu < 31)
    (hq0 : 0 < q) (hq : q ≤ 1000) (w16 : FrWord m0 16 (2 ^ 63 - 8) st.data) (w160 : FrWord m0 160 mu st.data) (w168 : FrWord m0 168 q st.data) (w200 : FrWord m0 200 qp.toNat st.data) (w120 : FrWord m0 120 (mu + 1) st.data)
    (r15 : reg st.data .r15 = BitVec.ofNat 64 (mu / 2)) (hpc : st.pc = Host.addrOf (k + 5153)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' p, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' lines' ((p, 8 * 2 ^ (mu / 2)) :: own) tensL st'.data → st'.pc = Host.addrOf (k + 5199) → p ≠ 0 → p.toNat % 8 = 0 → reg st'.data .r12 = qp → reg st'.data .r15 = BitVec.ofNat 64 0 →
      FrWord m0 288 (2 ^ (mu / 2)) st'.data → FrWord m0 296 p.toNat st'.data → FrWord m0 304 0 st'.data → FrWord m0 520 (mu / 2 * 2) st'.data → FrWord m0 528 mu st'.data → FrWord m0 656 (mu - 1) st'.data →
      FrWord m0 720 (off qp (8 * q)).toNat st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have hlo : mu / 2 < 16 := by omega
  obtain ⟨hl0, hlm⟩ := half_pow hmu
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (mu / 2), BitVec.ofNat 64 (2 ^ 63 - 8)]
  have hA : WideAt m0 recFrame [] atTe g := rfl
  have el := tens_word _ hlo
  have e8 : BinOp.apply .shl .W64 8#64 (BinOp.apply .and .W32 (BitVec.ofNat 64 (mu / 2)) 63#64) = BitVec.ofNat 64 (8 * 2 ^ (mu / 2)) := by rw [el]; exact shl_nat 8 (by omega)
  refine seg_walk H hS hp hk wTe hA (extra_nil _) hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun s1 hl1 _ ↦ ?_, fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atTe, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r15)
  · simp only [atTe, List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w16⟩⟩
  · refine (no_over hl1.2.1.1 (no_above (y := 2 ^ 63 - 8) e8 rfl (by omega) (by decide)) ?_).elim
    show (!CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 (mu / 2)) 63#64) (BitVec.ofNat 64 61)) = false
    rw [el, ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by decide), decide_eq_true (by omega)]
    rfl
  obtain ⟨hM1, -⟩ := seg_leaf (own1 := own) H hAr hS hk hA (extra_nil _) (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inl ⟨rfl, by decide⟩
  have hM1 := hM1.norm (L' := []) (by decide)
  have rg1 : ∀ r {v : Sym}, wTe.S1.reg r = some v → reg s1.data r = v.eval (atTe.envAt k g st.data) := fun r v h ↦ hl1.1.regs r v h
  have hdi1 : reg s1.data .rdi = BitVec.ofNat 64 (8 * 2 ^ (mu / 2)) := (rg1 .rdi rfl).trans e8
  refine alloc_mid halloc H hAr hSr site_tens hM1 hl1.2.2.1 hl1.2.2.2 hr1 (n := 8 * 2 ^ (mu / 2)) (by omega) (by rw [hdi1, nat64 (by omega)]) (rg1 .rsi (v := .lit 8) rfl)
    (fun s2 σ2 hM2 hpc2 h0 hR hsv2 hr2 hstop ↦ ?_) fun s2 σ2 hM2 hpc2 h0 h8 hno2 hsv2 hr2 ↦ ?_
  all_goals
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, BitVec.ofNat 64 (mu / 2), BitVec.ofNat 64 q, qp, BitVec.ofNat 64 mu, BitVec.ofNat 64 (mu + 1)]
    have hA2 : WideAt m0 recFrame [] atTa g2 := rfl
    refine seg_walk H hS hp hM2.kept wTa hA2 (extra_nil _) hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ (.refl s2) ⟨fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 hr3 ↦ ?_, trivial⟩
    · simp only [atTa, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rfl)
      · exact .inr (.inr ((hsv2 .r15 rfl).trans ((rg1 .r15 (v := .bin .and .W32 (.var 18) (.lit 63)) rfl).trans el)))
    · simp only [atTa, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM2.word w168 (by decide) (by decide))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, hM2.word w200 (by decide) (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM2.word w160 (by decide) (by decide))⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (hM2.word w120 (by decide) (by decide))⟩⟩
  · -- The allocation was refused.
    obtain ⟨hMr, -⟩ := seg_leaf (own1 := own) H hAr hS hM2.kept hA2 (extra_nil _) (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    refine refused_at H hS hp hMr.kept wX4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun p hp' ↦ ?_) rfl hl3.2.2 hr3 (by assumption) fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
    simp only [atX4, List.mem_cons, List.not_mem_nil, or_false] at hp'
    exact hp'.imp_right fun h ↦ ⟨8, by rw [h], by rw [h]; exact (hl3.1.regs .r14 (.reg .r14) rfl).trans ((hsv2 .r14 rfl).trans (rg1 .r14 (v := .lit 8) rfl))⟩
  · exact absurd ((is_eq hl3.2.1.2.1).mp ((and_same _).trans h0)) (by decide)
  · exact absurd ((is_eq hl3.2.1.2.1).mp ((and_same _).trans h0)) (by decide)
  · exact absurd ((and_same _).symm.trans ((is_eq hl3.2.1.1).mpr rfl)) h0
  · have h := congrArg BitVec.toNat ((is_eq hl3.2.1.1).mpr rfl)
    rw [show ((Sym.var 20).eval (atTa.envAt k g2 s2.data)).toNat = q from nat64 (by omega)] at h
    exact absurd h (Nat.pos_iff_ne_zero.mp hq0)
  obtain ⟨hM3, -⟩ := seg_leaf (own1 := own) H hAr hS hM2.kept hA2 (extra_nil _) (hM2.sub) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 296, 320), (0, 528, 544), (0, 664, 672), (0, 728, 736)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have hM3 := (hM2.trans_keep hM3).norm (L' := tensL) (by decide)
  have g1 : ∀ {o : Nat} {v : Sym} {x : Nat}, x < 2 ^ 64 → hasWord atTa wTa.S2 0 (o + 8) v = true → v.eval (atTa.envAt k g2 s2.data) = BitVec.ofNat 64 x → FrWord m0 o x s3.data := fun hx h e ↦ by
    have := wide_fr hA2 hl3 h
    rwa [e, nat64 hx] at this
  have emin : (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 (mu + 1)) (BitVec.ofNat 64 mu) then BitVec.ofNat 64 (mu + 1) else BitVec.ofNat 64 mu) = BitVec.ofNat 64 mu := by
    rw [ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by omega), decide_eq_false (by omega)]
    rfl
  refine cont s3 σ2 _ hM3 hl3.2.2 h0 h8 (hl3.1.regs .r12 (.var 21) rfl) (hl3.1.regs .r15 (.lit 0) rfl) ?_ (wide_fr hA2 hl3 (v := .var 18) (by decide +kernel)) (g1 (by decide) (v := .lit 0) (by decide +kernel) rfl) ?_ ?_ ?_ ?_ (hr2.trans hr3)
  · exact g1 (by omega) (v := .bin .shl .W64 (.lit 1) (.var 19)) (by decide +kernel) ((shl_nat 1 (by omega)).trans (by rw [Nat.one_mul]))
  · refine g1 (by omega) (v := .bin .and .W64 (.lit 2305843009213693950) (.ite (.cmp .ult .W64 (.var 23) (.var 22)) (.var 23) (.var 22))) (by decide +kernel) ((congrArg (BinOp.apply .and .W64 2305843009213693950#64) emin).trans ?_)
    exact (show ∀ mu < 31, BinOp.apply .and .W64 2305843009213693950#64 (BitVec.ofNat 64 mu) = BitVec.ofNat 64 (mu / 2 * 2) by decide +kernel) mu hmu
  · exact g1 (by omega) (v := .ite (.cmp .ult .W64 (.var 23) (.var 22)) (.var 23) (.var 22)) (by decide +kernel) emin
  · exact g1 (by omega) (v := .bin .add .W64 (.var 22) (.lit 18446744073709551615)) (by decide +kernel) ((show ∀ mu < 31, 0 < mu → BinOp.apply .add .W64 (BitVec.ofNat 64 mu) 18446744073709551615#64 = BitVec.ofNat 64 (mu - 1) by decide +kernel) mu hmu hmu0)
  · have := wide_fr hA2 hl3 (o := 720) (v := .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 20) (.lit 8))) (by decide +kernel)
    rwa [show (Sym.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 20) (.lit 8))).eval (atTa.envAt k g2 s2.data) = off qp (8 * q) from by
      show BinOp.apply .add .W64 qp (BinOp.apply .mul .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 8)) = _
      rw [mulN, addP, Nat.mul_comm]] at this

#guard_axioms room_high
#guard_axioms room_sks
#guard_axioms room_tens

end

end ProverAsm.Whir.Rec.Weights
