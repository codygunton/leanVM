module

public import ProverAsm.Whir.Rec.Weights.DensePacked
import all ProverAsm.Whir.Rec.Weights.DenseJobWalks
import ProverAsm.Whir.Rec.Weights.SegTac
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Weights.DenseLow
import ProverAsm.Whir.Rec.Weights.DenseRoomCalls
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the outputs (x86-64)

- `outs_room`: from directive 6059 to directive 6099 the code takes the buffer of the outputs, or ends at the refused allocation, and stores the environment of the job.
- `outs_made`: from directive 6059 to directive 6229, where the buffer holds the table of the queries.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.Whir.Open (itAt Lead)
open ProverX64V3Clmul.Whir.InduceBasis (PacksAt induceBasisJob induceBasisLabel induceBasis_run induceBasis_alone induceBasis_new)
open ProverX64V3Clmul.Whir.FnDisp (tasks)
open ProverAsm.Commit.X64.Keep (add_nat ult_nat eq_nat)
open LeanVM.Parameters LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the code writes from 6059 to 6099, and to 6229. -/
def outsE : List (Nat × Nat) := [(608, 624), (640, 648), (744, 752), (848, 856), (960, 984), (1168, 1192), (3136, 3168)]
def outsL : List (Nat × Nat) := [(16, 24), (48, 52), (608, 624), (640, 648), (744, 752), (848, 856), (960, 984), (1168, 1192), (3136, 3168)]

/-- The words of the environment of the second job: `c` its buffer, `b` the packs', `n` their number. -/
structure OutsEnv [Kraken.Labels] (m0 : MachineData) (c b : BitVec 64) (mu n : Nat) (m : MachineData) : Prop where
  w640 : FrWord m0 640 (fr m0 608).toNat m
  w608 : FrWord m0 608 (fr m0 744).toNat m
  w616 : FrWord m0 616 (fr m0 1168).toNat m
  w1168 : FrWord m0 1168 c.toNat m
  w1176 : FrWord m0 1176 (2 ^ (mu / 2)) m
  w1184 : FrWord m0 1184 (2 ^ mu) m
  w744 : FrWord m0 744 (fr m0 3136).toNat m
  w3136 : FrWord m0 3136 (fr m0 256).toNat m
  w3144 : FrWord m0 3144 (fr m0 456).toNat m
  w3152 : FrWord m0 3152 (fr m0 960).toNat m
  w3160 : FrWord m0 3160 (fr m0 952).toNat m
  w848 : FrWord m0 848 (2 ^ mu) m
  w960 : FrWord m0 960 n m
  w968 : FrWord m0 968 b.toNat m
  w976 : FrWord m0 976 n m

end

public section

theorem and_63 : ∀ mu < 31, BinOp.apply .and .W32 (BitVec.ofNat 64 mu) (BitVec.ofNat 64 63) = BitVec.ofNat 64 mu := by decide +kernel

theorem zext_8 : ∀ lo < 16, UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 lo)) = BitVec.ofNat 64 lo := by decide +kernel

theorem outs_word : ∀ mu < 31, BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (2 ^ mu)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 (mu / 2))) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 ^ (mu - mu / 2)) := by decide +kernel

theorem site_outs : (6071, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k kg : Nat} {st s0 : MachineState}

set_option maxHeartbeats 800000 in
/-- **The buffer of the outputs and the environment of their job.** -/
theorem outs_room (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {mu n : Nat} {b : BitVec 64} (hmu : mu < 31) (hn : n < 2 ^ 64) (w600 : FrWord m0 600 mu st.data) (w552 : FrWord m0 552 (mu / 2) st.data)
    (r12 : reg st.data .r12 = BitVec.ofNat 64 n) (rbp : reg st.data .rbp = b) (hpc : st.pc = Host.addrOf (k + 6059)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' c, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' lines' ((c, 24 * 2 ^ mu) :: own) outsE st'.data → (c, 24 * 2 ^ mu) ∉ own →
      st'.pc = Host.addrOf (k + 6099) → reg st'.data .rbx = BitVec.ofNat 64 (mu / 2) → reg st'.data .r12 = c → OutsEnv m0 c b mu n st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have hrf : recFrame = 7816 := rfl
  have h2 := Nat.two_pow_pos mu
  have h30 : 2 ^ mu ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have h15 : 2 ^ (mu / 2) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have e63 := and_63 mu hmu
  have edi : BinOp.apply .shl .W64 (BitVec.ofNat 64 24) (BinOp.apply .and .W32 (BitVec.ofNat 64 mu) (BitVec.ofNat 64 63)) = BitVec.ofNat 64 (24 * 2 ^ mu) := by rw [e63, shl_nat _ (by omega)]
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 n, b, BitVec.ofNat 64 mu]
  have hA : WideAt m0 recFrame [] rB0 g := rfl
  refine seg_walk H hS hp hk vB0 hA (extra_nil _) hpc (by seg_regs rB0) (by seg_words rB0 [List.nil_append] [word_nat w600]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
  · exact absurd (hl.2.1.1.symm.trans (no_above (x := mu) (y := 58) e63 rfl (by omega) (by decide))) (by decide)
  obtain ⟨hM1, fw, rg, -⟩ := seg_leaf (own1 := own) H hAr hS hk hA (extra_nil _) (fun _ h ↦ h) hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8), (0, 968, 992)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have hM1 := hM1.norm (L' := outsE) (by decide)
  have f960 : FrWord m0 960 n s1.data := by
    have := fw (o := 960) (v := .var 18) (by decide +kernel)
    rwa [show ((Sym.var 18).eval (rB0.envAt k g st.data)).toNat = n from nat64 hn] at this
  have f968 : FrWord m0 968 b.toNat s1.data := fw (o := 968) (v := .var 19) (by decide +kernel)
  have f976 : FrWord m0 976 n s1.data := by
    have := fw (o := 976) (v := .var 18) (by decide +kernel)
    rwa [show ((Sym.var 18).eval (rB0.envAt k g st.data)).toNat = n from nat64 hn] at this
  have f552 : FrWord m0 552 (mu / 2) s1.data := hM1.word w552 (by decide) (by decide)
  have a15 : reg s1.data .r15 = BitVec.ofNat 64 mu := (rg .r15 (v := .bin .and .W32 (.var 20) (.lit 63)) rfl).trans e63
  have a14 : reg s1.data .r14 = BitVec.ofNat 64 8 := rg .r14 (v := .lit 8) rfl
  have adi : reg s1.data .rdi = BitVec.ofNat 64 (24 * 2 ^ mu) := (rg .rdi (v := .bin .shl .W64 (.lit 24) (.bin .and .W32 (.var 20) (.lit 63))) rfl).trans edi
  refine alloc_mid halloc H hAr hSr site_outs hM1 hl.2.2.1 hl.2.2.2 hr1 (n := 24 * 2 ^ mu) (by omega) (by rw [adi, nat64 (by omega)]) (rg .rsi (v := .lit 8) rfl) (fun s2 σ2 hM2 hpc2 h0 hsv2 hr2 hstop ↦ ?_)
    fun s2 σ2 hM2 hpc2 h0 h8 hno2 hsv2 hr2 ↦ ?_
  all_goals
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, BitVec.ofNat 64 mu, BitVec.ofNat 64 (mu / 2)]
    have hA2 : WideAt m0 recFrame [] rB1 g2 := rfl
    have b18 : reg s2.data .rax = (Sym.var 18).eval (rB1.envAt k g2 s2.data) := rfl
    have b15 := (hsv2 .r15 rfl).trans a15
    have b552 : FrWord m0 552 (mu / 2) s2.data := hM2.word w552 (by decide) (by decide)
    refine seg_walk H hS hp hM2.kept vB1 hA2 (extra_nil _) hpc2 (by seg_regs rB1) (by seg_words rB1 [List.nil_append] [word_nat b552]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ (.refl s2) ⟨fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 hr3 ↦ ?_, trivial⟩
  · -- The buffer was refused.
    obtain ⟨hM3, -⟩ := seg_leaf (own1 := own) H hAr hS hM2.kept hA2 (extra_nil _) (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    refine refused_at (d := 8) H hS hp hM3.kept vBR ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun p hp' ↦ ?_) rfl hl3.2.2 hr3 fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
    simp only [rBR, List.mem_cons, List.not_mem_nil, or_false] at hp'
    exact hp'.imp_right fun h ↦ ⟨8, by rw [h], by rw [h]; exact (hl3.1.regs .r14 (.reg .r14) rfl).trans ((hsv2 .r14 rfl).trans a14)⟩
  · exact absurd ((is_eq hl3.2.1.1).mp ((and_same _).trans h0)) (by decide)
  · exact (h0 ((and_same _).symm.trans ((is_eq hl3.2.1.1).mpr rfl))).elim
  obtain ⟨hM3, fw3, rg3, -⟩ := seg_leaf H hAr hS hM2.kept hA2 (extra_nil _) hM2.sub hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 616, 632), (0, 648, 656), (0, 752, 760), (0, 856, 864), (0, 1176, 1200), (0, 3144, 3176)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have ptr : ∀ {o p : Nat}, hasWord rB1 vB1.S1 0 (o + 8) (.ptr 0 ((p + 8 : Nat) : Int)) = true → FrWord m0 o (fr m0 p).toNat s3.data := fun h ↦ by
    have := fw3 h
    rwa [wide_ptr hA2] at this
  have num : ∀ {o x : Nat} {v : Sym}, x < 2 ^ 64 → hasWord rB1 vB1.S1 0 (o + 8) v = true → v.eval (rB1.envAt k g2 s2.data) = BitVec.ofNat 64 x → FrWord m0 o x s3.data := fun hx h e ↦ by
    have := fw3 h
    rwa [e, nat64 hx] at this
  have e1 : (Sym.bin .shl .W64 (.lit 1) (.var 19)).eval (rB1.envAt k g2 s2.data) = BitVec.ofNat 64 (2 ^ mu) := (shl_nat 1 (by omega)).trans (by rw [Nat.one_mul])
  have e0 : (Sym.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 20))).eval (rB1.envAt k g2 s2.data) = BitVec.ofNat 64 (mu / 2) := zext_8 _ (by omega)
  have e2 : (Sym.bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 20)))).eval (rB1.envAt k g2 s2.data) = BitVec.ofNat 64 (2 ^ (mu / 2)) := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) _ = _
    rw [e0, shl_nat _ (by omega), Nat.one_mul]
  have up : ∀ {o x : Nat}, clear (frOf [(0, 616, 632), (0, 648, 656), (0, 752, 760), (0, 856, 864), (0, 1176, 1200), (0, 3144, 3176)]) o = true → clear [] o = true → o + 8 ≤ frN → FrWord m0 o x s2.data → FrWord m0 o x s3.data := fun h _ h' hw ↦ hM3.word hw h h'
  sorry

end

#guard_axioms outs_room

end

end ProverAsm.Whir.Rec.Weights
