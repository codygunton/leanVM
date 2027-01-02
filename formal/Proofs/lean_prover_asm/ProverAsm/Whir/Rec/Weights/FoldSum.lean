module

public import ProverAsm.Whir.Rec.Weights.FoldRow
import all ProverAsm.Whir.Rec.Weights.FoldWalks
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The folded rows: their weighted sum

`sum_all` (4557 to 4641): each folded value times its power of `λ` is added, and the sum goes to the frame. The sum needs no proof, as no later cut names it.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the sum writes. -/
def limS : List (Nat × Nat) := [(40, 48), (2864, 2880)]

/-- **The registers after the sum**: the rows of the opened commitment's codeword, the number of the powers, two constants, a scratch place. -/
structure SumRegs (m0 : MachineData) (dom q : Nat) (m : MachineData) : Prop where
  r10 : reg m .r10 = BitVec.ofNat 64 dom
  r14 : reg m .r14 = BitVec.ofNat 64 q
  r12 : reg m .r12 = BitVec.ofNat 64 9223372036854775808
  r13 : reg m .r13 = 1
  rdi : reg m .rdi = fr m0 336

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 : MachineState} {L : List (Nat × Nat)}

/-- **The loop of the sum**, from the value `i` on. -/
theorem sum_loop (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    {q dom : Nat} {vb pb : BitVec 64 × Nat} (hv : vb ∈ own) (hpb : pb ∈ own) (hne : vb ≠ pb) (hvq : 24 * q ≤ vb.2) (hpq : 24 * q ≤ pb.2) (hq : 24 * q + 24 < 2 ^ 64) {R : MachineState → Prop}
    (cont : ∀ st', Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own L st'.data → st'.pc = Host.addrOf (k + 4637) → Reaches s0 st' → SumRegs m0 dom q st'.data →
      FrWord m0 40 pb.1.toNat st'.data → Eventually (step1 Host.exe) R st') :
    ∀ (u i : Nat), i + u = q → 0 < u → ∀ {st : MachineState}, Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own L st.data → st.pc = Host.addrOf (k + 4574) → Reaches s0 st →
      SumRegs m0 dom q st.data → FrWord m0 40 pb.1.toNat st.data → reg st.data .r9 = vb.1 → reg st.data .rsi = pb.1 → reg st.data .rax = BitVec.ofNat 64 (24 * i + 16) → reg st.data .r11 = BitVec.ofNat 64 u →
      Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  intro u
  induction u with
  | zero => intro i _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ u ih =>
    intro i hiu _ st hM hpc hr G w40 r9 rsi rax r11
    have hk := hM.kept
    have hEx := (extra_one H hk hv (o := 24 * i) (n := 24) (by decide) (by omega)).cons (extra_one H hk hpb (o := 24 * i) (n := 24) (by decide) (by omega)) fun r' hr' ↦ by
      obtain rfl := List.mem_singleton.mp hr'
      exact parts_apart H hk hv hpb hne (Nat.succ_pos _) (Nat.succ_pos _) (by omega) (by show 24 * i + 24 ≤ pb.2; omega)
    let g := gv st.data [.mm8, .mm9] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [off vb.1 (24 * i), off pb.1 (24 * i), vb.1, pb.1, BitVec.ofNat 64 (24 * i + 16), BitVec.ofNat 64 (u + 1)]
    have hA : WideAt m0 recFrame [(off vb.1 (24 * i), 24), (off pb.1 (24 * i), 24)] at11 g := rfl
    have esub : BinOp.apply .sub .W64 (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 u := by
      rw [ProverAsm.Commit.X64.Keep.sub_nat (by omega) (by omega)]
      rfl
    have al : ∀ p : BitVec 64, BinOp.apply .add .W64 p (BitVec.ofNat 64 (24 * i + 16)) = off p (24 * i) + BitVec.ofInt 64 ((16 : Nat) : Int) := fun p ↦ by
      rw [addP, BitVec.ofInt_natCast]
      unfold off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine seg_walk H hS hp hk w11 hA hEx hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_)
      (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr ⟨fun s1 hl hr1 ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
    · simp only [at11, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr r9)
      · exact .inr (.inr rsi)
      · exact .inr (.inr rax)
      · exact .inr (.inr r11)
    · obtain rfl := List.mem_singleton.mp hw'
      exact ⟨rfl, .inl ⟨rfl, by decide, w40⟩⟩
    · simp only [at11, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact ⟨0, _, rfl, rfl, al _⟩
      · exact ⟨1, _, rfl, rfl, al _⟩
    · intro j hj
      have hj : j < 8 := Nat.lt_of_mul_lt_mul_left (a := 64) (show 64 * j < 64 * 8 from hj)
      simp only [at11, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> (interval_cases j <;> rfl)
    all_goals
      obtain ⟨hM1, -, rg, -⟩ := seg_leaf H hAr hS hk hA hEx hM.sub hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) w8_lims.2.2.2.1 fun p hp' ↦ absurd hp' List.not_mem_nil
      have w40' := hM1.word w40 (by decide) (by decide)
      have hM1 := hM.trans_keep hM1
      rw [show frOf [] = [] from rfl, List.append_nil] at hM1
      have G1 : SumRegs m0 dom q s1.data := ⟨(rg .r10 rfl).trans G.r10, (rg .r14 rfl).trans G.r14, (rg .r12 rfl).trans G.r12, (rg .r13 rfl).trans G.r13, (rg .rdi rfl).trans G.rdi⟩
      have h1 := (not_eq hl.2.1.1).mp
      have h1 : BitVec.ofNat 64 u = BitVec.ofNat 64 0 → _ = false := fun h ↦ h1 (esub.trans h)
    · have hu : 0 < u := Nat.pos_of_ne_zero fun h ↦ absurd (h1 (by rw [h])) Bool.noConfusion
      refine ih (i + 1) (by omega) hu hM1 hl.2.2 hr1 G1 w40' (rg .r9 rfl) (rg .rsi rfl) ((rg .rax rfl).trans ?_) ((rg .r11 rfl).trans esub)
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * i + 16)) = _
      rw [ProverAsm.Commit.X64.Keep.add_nat]
      congr 1
      omega
    · exact cont s1 hM1 hl.2.2 hr1 G1 w40'

/-- **The weighted sum**: from 4557 to 4641. -/
theorem sum_all (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    {q dom : Nat} {vb pb : BitVec 64 × Nat} (hv : vb ∈ own) (hpb : pb ∈ own) (hne : vb ≠ pb) (hvq : 24 * q ≤ vb.2) (hpq : 24 * q ≤ pb.2) (hq : 24 * q + 24 < 2 ^ 64) (hq0 : 0 < q) (hd0 : 0 < dom)
    (hdom : dom < 2 ^ 64) {st : MachineState} (hM : Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own L st.data) (hpc : st.pc = Host.addrOf (k + 4557)) (hr : Reaches s0 st)
    (r11 : reg st.data .r11 = BitVec.ofNat 64 q) (w2160 : FrWord m0 2160 pb.1.toNat st.data) (w2168 : FrWord m0 2168 q st.data) (w656 : FrWord m0 656 dom st.data) (w176 : FrWord m0 176 vb.1.toNat st.data)
    {R : MachineState → Prop} (cont : ∀ st', Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 d1 own1 recFrame σ' lines' own (L ++ limS) st'.data → st'.pc = Host.addrOf (k + 4641) → Reaches s0 st' →
      SumRegs m0 dom q st'.data → FrWord m0 40 pb.1.toNat st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hk := hM.kept
  obtain ⟨e1, e2, -⟩ := shuffle_region hE hI htb (by decide) (Nat.le_trans (by decide) hS) hk
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [addrOf ".LCPI660_0", BitVec.ofNat 64 q, pb.1, 0, BitVec.ofNat 64 dom, vb.1]
  have hA : WideAt m0 recFrame [(addrOf ".LCPI660_0", 16)] at10 g := rfl
  refine seg_walk H hS hp hk w10 hA e1 hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
  · simp only [at10, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r11)
  · simp only [at10, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, w2160⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w2168⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w656⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, w176⟩⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hp'
    show (BinOp.apply .and .W64 ((at10.envAt k g st.data).base 1 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [wide_base' (i := 0) hA rfl, ofInt0, and_15, e2]
    decide
  · exfalso
    have h1 : BitVec.ofNat 64 q = BitVec.ofNat 64 0 := (and_same _).symm.trans ((is_eq hl.2.1.1).mpr rfl)
    have := ofNat_inj64 (by omega) (by decide) h1
    omega
  obtain ⟨hM1, fw1, rg, rp⟩ := seg_leaf H hAr hS hk hA e1 hM.sub hl (f' := recFrame) (o := 8) rfl (by omega) w8_lims.2.2.1 fun p hp' ↦ .inl (by
    obtain rfl := List.mem_singleton.mp hp'
    exact ⟨rfl, by decide⟩)
  have hM1 := hM.trans_keep hM1
  refine sum_loop (dom := dom) hE hI htb hS hp hv hpb hne hvq hpq hq (fun s2 hM2 hpc2 hr2 G2 w40 ↦ ?_) q 0 (by omega) hq0 hM1 hl.2.2 hr1 ⟨rg .r10 rfl, rg .r14 rfl, rg .r12 rfl, rg .r13 rfl, rp .rdi (o := 336) rfl⟩
    (fw1 (o := 40) (v := .var 20) (by decide +kernel)) (rg .r9 rfl) (rg .rsi rfl) (rg .rax rfl) (rg .r11 rfl)
  have hk2 := hM2.kept
  let g2 := gv s2.data [.mm9] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 dom]
  have hA2 : WideAt m0 recFrame [] at12 g2 := rfl
  have hE2 : Extra S m0 s2.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  refine seg_walk H hS hp hk2 w12 hA2 hE2 hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) ⟨trivial, trivial, trivial⟩ hr2 ⟨fun s3 hl3 _ ↦ ?_, fun s3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [at12, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr G2.r10)
  · intro j hj
    have hj : j < 8 := Nat.lt_of_mul_lt_mul_left (a := 64) (show 64 * j < 64 * 8 from hj)
    obtain rfl := List.mem_singleton.mp hp'
    interval_cases j <;> rfl
  · obtain rfl := List.mem_singleton.mp hp'
    exact wide_aligned H hA2 (by decide) (by omega) (o := 2864) (by decide) (by decide)
  · exfalso
    have h1 : BitVec.ofNat 64 dom = BitVec.ofNat 64 0 := (and_same _).symm.trans ((is_eq hl3.2.1.1).mpr rfl)
    have := ofNat_inj64 hdom (by decide) h1
    omega
  obtain ⟨hM3, -, rg3, -⟩ := seg_leaf H hAr hS hk2 hA2 hE2 hM2.sub hl3 (f' := recFrame) (o := 8) rfl (by omega) w8_lims.2.2.2.2 fun p hp' ↦ .inl (by
    obtain rfl := List.mem_singleton.mp hp'
    exact ⟨rfl, by decide⟩)
  have w40' := hM3.word w40 (by decide) (by decide)
  have hM3 := hM2.trans_keep hM3
  rw [List.append_assoc] at hM3
  exact cont s3 hM3 hl3.2.2 hr3 ⟨rg3 .r10 rfl, (rg3 .r14 rfl).trans G2.r14, (rg3 .r12 rfl).trans G2.r12, (rg3 .r13 rfl).trans G2.r13, (rg3 .rdi rfl).trans G2.rdi⟩ w40'

end

#guard_axioms sum_all

end

end ProverAsm.Whir.Rec.Weights
