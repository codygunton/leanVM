module

public import ProverAsm.Whir.Rec.Zero.EntryTasks
import all ProverAsm.Whir.Rec.Zero.EntryWalks
import ProverAsm.Whir.Rec.Kit.Arg
import ProverAsm.Whir.Rec.Weights.GlueChunks
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Whir.Open.Calls.Malloc
import ProverAsm.Heavy

/-!
# The recursive prover's entry: the output of the projection (x86-64)

`enter_alloc`: from directive 195 to `AtProject` (250). The closure of the projection's job is laid out, and its output is taken from `malloc`; a refused call ends at the named stop.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Whir.Open (malloc_step)
open ProverAsm.Commit.X64.Keep (add_nat sub_nat ult_nat eq_nat)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges that the fifth part writes, before the call and after it. -/
def limQ : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 184, 192), (0, 544, 552), (0, 1176, 1248)]
def limX : List (Nat × Nat × Nat) := [(0, 408, 416), (0, 968, 992), (0, 1512, 1520), (0, 1688, 1704)]

end

public section

theorem site_out : (230, some "malloc@GOTPCREL") ∈ callsIn recCode 0 recCode.length := by heavy_decide

/-- The words of the terms say that the 136 bytes moved. -/
theorem moves_words [Host] {m m' : MachineData} {p p' : BitVec 64} {n : Nat} (h : ∀ j < n, ∃ v, WordAt m.dmem (off p (8 * j)) 8 v ∧ WordAt m'.dmem (off p' (8 * j)) 8 v) : Moves m.dmem m'.dmem p p' (8 * n) := fun i hi ↦ by
  obtain ⟨v, h1, h2⟩ := h (i / 8) (by omega)
  have h3 := moves_word h1 h2 (i % 8) (Nat.mod_lt _ (by decide))
  rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at h3
  exact h3

theorem cons_swap {α : Type} (x : α) (A B : List α) : x :: (A ++ B) = ([x] ++ A) ++ B := rfl

theorem moved_mem (a : RecArgs) (m0 : MachineData) {j : Nat} (hj : j < 17) : (3136 + 8 * j, wordOf m0.dmem (off a.basis (24 + 8 * j)) 8) ∈ words115 a m0 :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun j ↦ (3136 + 8 * j, wordOf m0.dmem (off a.basis (24 + 8 * j)) 8)) (List.mem_range.mpr hj))

/-- **The terms' bytes in the frame.** -/
theorem terms_move [Host] {a : RecArgs} {m0 m : MachineData} (hw : ArgWords a m0.dmem) (h : ∀ j < 17, FrWord m0 (3136 + 8 * j) (wordOf m0.dmem (off a.basis (24 + 8 * j)) 8) m) :
    Moves m0.dmem m.dmem (off a.basis 24) (fr m0 3136) 136 := by
  have h1 : Moves m0.dmem m.dmem (off a.basis 24) (fr m0 3136) (8 * 17) := moves_words fun j hj ↦ by
    refine ⟨wordOf m0.dmem (off a.basis (24 + 8 * j)) 8, ?_, ?_⟩
    · have h2 := hw.basis (3 + j) (by omega)
      rw [nat64 (wordOf_lt _ _), show 8 * (3 + j) = 24 + 8 * j by omega] at h2
      rw [off_off]
      exact h2
    · rw [← fr_off]
      exact h j hj
  rw [show 8 * 17 = 136 by decide] at h1
  exact h1

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {R : MachineState → Prop}

theorem enter_alloc (hp : Placed recCode k) (hmal : MallocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hB : RecShape a)
    (h1 : At58 rt S σ T pool wp tb cell sc a m0 m1) (h : At195 rt S σ T pool wp tb cell sc a m0 m1 st.data) (hpc : st.pc = Host.addrOf (k + 195)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ', AtProject rt S σ T pool wp tb cell sc a m0 σ' sc.lines a.psBufs a.sponge T st'.data → st'.pc = Host.addrOf (k + 250) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hN := nums hE hB
  have hw := arg_words hE hN
  have hk := h.mid.kept
  obtain ⟨hl1, hl2⟩ := hN.lanes
  obtain ⟨hf0, hf1⟩ := h.few
  have hlen : a.stack.length < 2 ^ 64 := by
    have : 2 ^ (a.μ - 6) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by have := hN.mu; omega)
    rw [hN.len]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hl2 this (Nat.two_pow_pos _)) (by decide)
  obtain ⟨N, hNd⟩ : ∃ N, N = a.nLanes * partsA T a := ⟨_, rfl⟩
  have hN0 : 0 < N := hNd ▸ Nat.mul_pos hl1 hf0
  have hN1 : N < 2 ^ 22 := by
    rw [hNd]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ hl2) (Nat.le_of_lt hf1)) (by decide)
  -- The words of the earlier parts, off what this part writes.
  have keep : ∀ {L : List (Nat × Nat)}, ([48, 72, 96, 184, 208, 280, 560].all fun o ↦ clear L o) = true → clear L 3136 136 = true → ([88, 136, 216, 256, 336, 368, 376, 464, 736, 288, 752].all fun o ↦ clear L o) = true →
      ∀ x ∈ words115 a m0 ++ words167 a ++ [(288, partsA T a), (752, perA T a)], clear L x.1 = true ∧ x.1 + 8 ≤ frN := fun a1 a2 a3 x hx ↦ by
    rw [List.append_assoc] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact words115_ok a m0 a1 a2 x hx
    · have h9 : x.1 ∈ [88, 136, 216, 256, 336, 368, 376, 464, 736, 288, 752] := by
        simp only [words167, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      refine ⟨List.all_eq_true.mp a3 _ h9, ?_⟩
      have h10 : x.1 ≤ 752 := (show ∀ o ∈ [88, 136, 216, 256, 336, 368, 376, 464, 736, 288, 752], o ≤ 752 by decide) _ h9
      show x.1 + 8 ≤ 7816 + 8 + 8
      omega
  obtain ⟨hE1, hgw⟩ := got_region H hk (l := "malloc") (by decide)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (partsA T a), BitVec.ofNat 64 a.stack.length, a.stackBuf, BitVec.ofNat 64 a.nLanes, gotAddr "malloc"]
  have hA : WideAt m0 recFrame [(gotAddr "malloc", 8)] atQ g := rfl
  have vn : (Sym.bin .mul .W64 (.var 18) (.var 21)).eval (atQ.envAt k g st.data) = BitVec.ofNat 64 N := by
    show BinOp.apply .mul .W64 (BitVec.ofNat 64 (partsA T a)) (BitVec.ofNat 64 a.nLanes) = _
    rw [mul_nat, Nat.mul_comm, hNd]
  have v24 : (Sym.bin .add .W64 (.bin .mul .W64 (.bin .mul .W64 (.var 18) (.var 21)) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.bin .mul .W64 (.var 18) (.var 21)) (.lit 8)) (.lit 2))).eval (atQ.envAt k g st.data) = BitVec.ofNat 64 (24 * N) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.bin .mul .W64 (.var 18) (.var 21)).eval _) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 ((Sym.bin .mul .W64 (.var 18) (.var 21)).eval _) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
    rw [vn, mul_nat, mul_nat, add_nat]
    congr 1
    omega
  refine seg_walk H hS hp hk wQ hA hE1 hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
  · simp only [atQ, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h.r13)
    · exact .inr (.inr h.rsi)
    · exact .inr (.inr h.rdx)
  · simp only [atQ, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, h.words (48, a.stackBuf.toNat) (by simp [words115])⟩⟩
    · refine ⟨rfl, .inl ⟨rfl, by decide, ?_⟩⟩
      rw [show (Sym.var 21).eval (atQ.envAt k g st.data) = BitVec.ofNat 64 a.nLanes from rfl, nat64 (by omega)]
      exact h.words (464, a.nLanes) (by simp [words167])
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · exfalso
    have h2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.bin .add .W64 (.bin .mul .W64 (.bin .mul .W64 (.var 18) (.var 21)) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.bin .mul .W64 (.var 18) (.var 21)) (.lit 8)) (.lit 2))).eval (atQ.envAt k g st.data))
      ((Sym.bin .add .W64 (.bin .mul .W64 (.bin .mul .W64 (.var 18) (.var 21)) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.bin .mul .W64 (.var 18) (.var 21)) (.lit 8)) (.lit 2))).eval (atQ.envAt k g st.data))) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [v24, and_self64, eq_nat (by omega) (by decide), decide_eq_true_eq] at h2
    omega
  · obtain ⟨M1, rw1, rg1, rp1⟩ := seg_leaf H hAr hS hk hA hE1 (fun _ h ↦ h) hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := limQ) (by decide +kernel) fun p hp' ↦ .inl ((show ∀ p ∈ limQ, p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame by decide) p hp')
    have hdi : reg s1.data .rdi = BitVec.ofNat 64 (24 * N) := (rg1 .rdi rfl).trans v24
    have ptr : ∀ o : Nat, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (atQ.envAt k g st.data) = fr m0 o := fun o ↦ wide_ptr hA o
    have hret : retOf s1.data = Host.addrOf (k + 231) := hl.2.2.2
    refine malloc_step (F := recFrame) (n := 8) (N := 24 * N) H hAr hmal hSr (by decide) (by decide) M1.kept hl.2.2.1 (by rw [hdi, nat64 (by omega)]) (by omega) hr1 fun s2 σ2 hpc2 hsp2 ⟨hsv, hf2, hs2, hps2⟩ hr12 hr2 hcase ↦ ?_
    have W1 := fun x hx ↦ M1.word (h.words x hx) (keep (L := frOf limQ) (by decide) (by decide) (by decide) x hx).1 (keep (L := frOf limQ) (by decide) (by decide) (by decide) x hx).2
    obtain ⟨own2, hk2, hsub2, hax, hrf⟩ : ∃ own2, CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 sc.lines own2 s2.data ∧ (∀ b ∈ own0 a m0, b ∈ own2) ∧
        ((reg s2.data .rax = 0 ∨ reg s2.data .rax ≠ 0 ∧ (reg s2.data .rax).toNat % 8 = 0 ∧ own2 = (reg s2.data .rax, 24 * N) :: own0 a m0)) ∧ (reg s2.data .rax = 0 → Host.refuses) := by
      rcases hcase with ⟨h0, hrf, hk2⟩ | ⟨h0, hal, -, hk2⟩
      · exact ⟨_, hk2, fun _ h ↦ h, .inl h0, fun _ ↦ hrf⟩
      · exact ⟨_, hk2, fun _ h ↦ List.mem_cons_of_mem _ h, .inr ⟨h0, hal 3 (by decide) (by omega), rfl⟩, fun h ↦ absurd h h0⟩
    have M2 : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem (own0 a m0) recFrame σ2 sc.lines own2 (frOf limQ) s2.data := by
      have hf := M1.frame.trans hf2
      rw [List.append_nil] at hf
      exact ⟨⟨hk2, hf, M1.same.trans hs2, hsub2⟩, fun q hq ↦ (hps2 q hq).trans (M1.state q hq)⟩
    have w2 : ∀ {o v : Nat}, FrWord m0 o v s1.data → clear [] o = true → o + 8 ≤ frN → FrWord m0 o v s2.data := fun hx h1 h2 ↦
      (Mid.word (L := []) ⟨⟨hk2, hf2, hs2, hsub2⟩, hps2⟩ hx h1 h2)
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (24 * N)]
    have hA2 : WideAt m0 recFrame [] atX g2 := rfl
    have hE0 : Extra S m0 s2.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
    have w176 : FrWord m0 176 (24 * N) s1.data := by
      have := rw1 (o := 176) (v := .bin .add .W64 (.bin .mul .W64 (.bin .mul .W64 (.var 18) (.var 21)) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.bin .mul .W64 (.var 18) (.var 21)) (.lit 8)) (.lit 2))) (by decide +kernel)
      rwa [v24, nat64 (by omega)] at this
    refine seg_walk H hS hp hk2 wX hA2 hE0 (hpc2.trans hret) (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial, trivial⟩ (.refl s2) ⟨fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 hr3 ↦ ?_, trivial⟩
    · obtain rfl := List.mem_singleton.mp hw'
      refine ⟨rfl, .inl ⟨rfl, by decide, ?_⟩⟩
      rw [show (Sym.var 18).eval (atX.envAt k g2 s2.data) = BitVec.ofNat 64 (24 * N) from rfl, nat64 (by omega)]
      exact w2 w176 rfl (by decide)
    · have h0 : reg s2.data .rax = 0 := by
        have h2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0) = true := hl3.2.1.1
        rw [and_self64] at h2
        exact (is_eq h2).mpr rfl
      refine .done _ (stop _ (rec_lib (fails := (· = 0)) site_out rfl hr1 hl.2.2.1 hret hr12 hpc2 hsp2 h0 hr3 (.inl ⟨hl3.2.2.1, ?_, hrf h0⟩)))
      rw [show reg s3.data .rdi = _ from hl3.1.regs .rdi (.lit 8) rfl]
      exact (show BitVec.ofNat 64 8 ≠ 0 by decide)
    · rcases hax with h0 | ⟨h0, hal, hown⟩
      · have h2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s2.data .rax) (reg s2.data .rax)) (BitVec.ofNat 64 0) = false := hl3.2.1.1
        rw [and_self64, h0] at h2
        exact absurd h2 (by decide)
      refine cont s3 σ2 ?_ hl3.2.2 (hr2.trans hr3)
      obtain ⟨M3, rw3, rg3, -⟩ := seg_leaf H hAr hS hk2 hA2 hE0 hsub2 hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := limX) (by decide +kernel) fun p hp' ↦ .inl ((show ∀ p ∈ limX, p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame by decide) p hp')
      have ptr2 : ∀ o : Nat, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (atX.envAt k g2 s2.data) = fr m0 o := fun o ↦ wide_ptr hA2 o
      have MA := M2.trans_keep M3
      have MB := h.mid.trans_keep MA
      have hlv : a.laneVars = a.μ - 6 := rfl
      -- The words of all parts.
      have W2 : ∀ x ∈ words115 a m0 ++ words167 a ++ [(288, partsA T a), (752, perA T a)], FrWord m0 x.1 x.2 s3.data := fun x hx ↦
        MA.word (h.words x hx) (keep (L := frOf limQ ++ frOf limX) (by decide) (by decide) (by decide) x hx).1 (keep (L := frOf limQ ++ frOf limX) (by decide) (by decide) (by decide) x hx).2
      have W3 : ∀ x ∈ words58 a, FrWord m0 x.1 x.2 s3.data := fun x hx ↦ by
        have h9 : clear (frOf limB ++ frOf limC ++ frOf limP ++ (frOf limQ ++ frOf limX)) x.1 = true ∧ x.1 + 8 ≤ frN := by
          simp only [words58, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by rfl, Nat.le_of_ble_eq_true rfl⟩
        exact MB.word (h1.words x hx) h9.1 h9.2
      have w3 : ∀ {o v : Nat}, FrWord m0 o v s1.data → clear (frOf limX) o = true → o + 8 ≤ frN → FrWord m0 o v s3.data := fun hx h1 h2 ↦ M3.word (w2 hx rfl h2) h1 h2
      have cs : ∀ r, calleeSaved r = true → reg s2.data r = reg s1.data r := hsv
      have r13 : reg s3.data .r13 = BitVec.ofNat 64 N := (rg3 .r13 rfl).trans ((cs .r13 rfl).trans ((rg1 .r13 rfl).trans vn))
      have r13n : (reg s3.data .r13).toNat = N := by rw [r13, nat64 (by omega)]
      have rbx : reg s3.data .rbx = reg s2.data .rax := rg3 .rbx (v := .reg .rax) rfl
      have kr : ∀ r ∈ [Reg64.r12, .r14, .rbp], reg s3.data r = reg m1 r := fun r hr ↦ by
        refine Eq.trans ?_ (h.keep r hr)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        exacts [(rg3 .r12 rfl).trans ((cs .r12 rfl).trans (rg1 .r12 rfl)), (rg3 .r14 rfl).trans ((cs .r14 rfl).trans (rg1 .r14 rfl)), (rg3 .rbp rfl).trans ((cs .rbp rfl).trans (rg1 .rbp rfl))]
      have w960 : FrWord m0 960 N s3.data := by
        have := rw3 (o := 960) (v := .reg .r13) (by decide +kernel)
        rwa [show (Sym.reg .r13).eval (atX.envAt k g2 s2.data) = reg s2.data .r13 from rfl, (cs .r13 rfl).trans ((rg1 .r13 rfl).trans vn), nat64 (by omega)] at this
      have w968 : FrWord m0 968 (reg s2.data .rax).toNat s3.data := rw3 (o := 968) (v := .reg .rax) (by decide +kernel)
      have hblk : blkAt s3.data.dmem (fr m0 960) 24 = [(reg s2.data .rax, 24 * N)] := by
        unfold blkAt
        rw [show wordOf s3.data.dmem (fr m0 960) 8 = N from w960.2, ite_eq_right (by omega), ← fr_off, show wordOf s3.data.dmem (fr m0 (960 + 8)) 8 = _ from w968.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hsame : OwnSame ((a.ps, proverStateBytes) :: own0 a m0) m0.dmem s3.data.dmem := fun b hb q hq ↦ by
        refine Eq.trans ?_ (h1.same b hb q hq)
        rcases List.mem_cons.mp hb with rfl | hb
        · exact MB.state q hq
        · exact MB.same b hb q hq
      obtain ⟨hst, hho⟩ := state_entry hE
      have hown0 : ∀ {b}, b ∈ blkAt m0.dmem a.basis 24 ∨ b ∈ stayBlocks a m0.dmem ∨ b ∈ a.psBufs.blocks → b ∈ own0 a m0 := fun h ↦ by
        rcases h with h | h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ (List.mem_append_right _ h)
      have cl : ∀ {o : Nat} (p : Nat), hasWord atQ wQ.S1 0 (o + 8) (.ptr 0 ((p + 8 : Nat) : Int)) = true → clear (frOf limX) o = true → o + 8 ≤ frN → FrWord m0 o (frA m0 p) s3.data := fun p h1 h2 h3 ↦ by
        have := rw1 h1
        rw [ptr p] at this
        exact w3 this h2 h3
      refine ⟨⟨?_, fun b hb ↦ hsame b (List.mem_cons_of_mem _ (hown0 (.inr (.inl hb)))), fun w hw' ↦ ?_, W2 (72, wordOf m0.dmem a.data 8) (by simp [words115]), hho, ?_⟩, fun b hb ↦ hsame b (List.mem_cons_of_mem _ (hown0 (.inl hb))), ⟨?_, fun w hw' ↦ ?_⟩, by rw [r13, hNd]; rfl, ?_,
        (rg3 .r15 (v := .reg .r13) rfl).trans (rg3 .r13 rfl).symm, (kr .r14 (by simp)).trans h1.r14, (kr .r12 (by simp)).trans h1.r12, ?_, by rw [r13n]; exact w960, by rw [r13n]; exact w3 w176 (by decide) (by decide), ?_, W2 (464, a.nLanes) (by simp [words167]), fun i hi ↦ ?_, ?_⟩
      · have h9 := MA.kept
        rw [hown, own0, cons_swap] at h9
        rw [hblk]
        exact h9
      · simp only [zeroWords1, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact W2 (216, 6) (by simp [words167])
        · exact W2 (368, a.nLanes) (by simp [words167])
        · have := rw1 (o := 536) (v := .lit 384307168202282325) (by decide +kernel)
          rw [show (Sym.lit 384307168202282325).eval (atQ.envAt k g st.data) = BitVec.ofNat 64 384307168202282325 from rfl, nat64 (by decide)] at this
          exact w3 this (by decide) (by decide)
        · exact W3 (544, a.data.toNat) (by simp [words58])
        · exact W2 (736, 64) (by simp [words167])
        · exact W3 (2064, a.levels.length) (by simp [words58])
        · exact W3 (2072, a.config.toNat) (by simp [words58])
        · exact W3 (2080, a.configBufs.folds.toNat) (by simp [words58])
        · exact W3 (2648, a.configBufs.rates.toNat) (by simp [words58])
        · exact MB.word (o := 7824) h1.arg (by decide) (by decide)
      · exact Eqs.proverState (own := own0 a m0) (fun i hi ↦ hsame _ List.mem_cons_self _ (inRange_lt' hi)) (fun b hb ↦ hsame b (List.mem_cons_of_mem _ hb)) (fun b hb ↦ hown0 (.inr (.inr hb))) hst
      · exact terms_move hw fun j hj ↦ W2 (3136 + 8 * j, wordOf m0.dmem (off a.basis (24 + 8 * j)) 8) (List.mem_append_left _ (List.mem_append_left _ (moved_mem a m0 hj)))
      · rw [hlv] at hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact W3 (16, a.stack.length) (by simp [words58])
        · exact W2 (48, a.stackBuf.toNat) (by simp [words115])
        · exact W2 (88, a.nTerms) (by simp [words167])
        · exact W2 (96, a.B.a.size) (by simp [words115])
        · exact W2 (184, 2 ^ (a.μ - 6)) (by simp [words115])
        · exact W2 (208, _) (by simp [words115])
        · exact W2 (280, _) (by simp [words115])
        · exact W2 (376, a.nTerms) (by simp [words167])
        · exact W2 (560, _) (by simp [words115])
      · rw [rbx]
        exact ⟨w968, h0, hal⟩
      · rw [kr .rbp (by simp), h1.rbp]
        obtain ⟨q, rest, hh⟩ := hN.head
        have := hN.mu
        rw [hh]
        show BitVec.ofNat 64 (a.μ - 6 + a.ρ) = BitVec.ofNat 64 (a.ρ + a.μ - 6)
        congr 1
        omega
      · rw [hlv]
        refine ⟨?_, ?_, W2 (288, partsA T a) (by simp), W2 (336, 2 ^ (a.μ - 6)) (by simp [words167]), W2 (752, perA T a) (by simp)⟩
        · rw [blocks_eq hN]
          exact W2 (136, _) (by simp [words167])
        · rw [hN.lowVars]
          exact W2 (256, 10) (by simp [words167])
      · have hi : i < 9 := hi
        interval_cases i
        · exact cl 288 (by decide +kernel) (by decide) (by decide)
        · exact cl 752 (by decide +kernel) (by decide) (by decide)
        · exact cl 136 (by decide +kernel) (by decide) (by decide)
        · exact w3 (rw1 (o := 1192) (v := .var 20) (by decide +kernel)) (by decide) (by decide)
        · have := rw1 (o := 1200) (v := .var 19) (by decide +kernel)
          rw [show (Sym.var 19).eval (atQ.envAt k g st.data) = BitVec.ofNat 64 a.stack.length from rfl, nat64 hlen] at this
          exact w3 this (by decide) (by decide)
        · exact cl 336 (by decide +kernel) (by decide) (by decide)
        · exact cl 256 (by decide +kernel) (by decide) (by decide)
        · exact cl 3136 (by decide +kernel) (by decide) (by decide)
        · exact cl 376 (by decide +kernel) (by decide) (by decide)
      · rw [rbx]
        refine ⟨rw3 (o := 400) (v := .reg .rax) (by decide +kernel), fun i hi ↦ ?_, ?_⟩
        · have hi : i < 2 := hi
          interval_cases i
          · have := rw3 (o := 1680) (v := .ptr 0 ((400 + 8 : Nat) : Int)) (by decide +kernel)
            rwa [ptr2] at this
          · have := rw3 (o := 1688) (v := .ptr 0 ((1168 + 8 : Nat) : Int)) (by decide +kernel)
            rwa [ptr2] at this
        · have := rw3 (o := 1504) (v := .ptr 0 ((1680 + 8 : Nat) : Int)) (by decide +kernel)
          rwa [ptr2] at this
  · exfalso
    have h2 : (CmpOp.apply .ult .W64 ((Sym.bin .mul .W64 (.var 18) (.var 21)).eval (atQ.envAt k g st.data)) (BitVec.ofNat 64 384307168202282325) || CmpOp.apply .eq .W64 ((Sym.bin .mul .W64 (.var 18) (.var 21)).eval (atQ.envAt k g st.data)) (BitVec.ofNat 64 384307168202282325)) = false := hl.2.1.1
    rw [vn, ult_nat (by omega) (by decide), decide_eq_true (by omega), Bool.true_or] at h2
    cases h2

end

#guard_axioms enter_alloc

end

end ProverAsm.Whir.Rec.Zero
