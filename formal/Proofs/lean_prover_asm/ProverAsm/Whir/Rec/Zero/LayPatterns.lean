module

public import ProverAsm.Whir.Rec.Zero.LayBlocks
public import ProverAsm.Whir.Rec.Zero.PatWalks
import all ProverAsm.Whir.Rec.Zero.PatWalks
import ProverAsm.Whir.Rec.Zero.LayArith
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Weights.GlueChunks
public import ProverAsm.Whir.Rec.Weights.FoldCalls
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# The layout of the patterns' weights' job (x86-64)

`lay_patterns`: from the rings' tables (directive 1333, `AtRings`) to directive 1397 (`AtPatterns`): the code moves the `Vec` of the tables, allocates the weights by `__rust_alloc`, and lays out the closure and the chain of
pointers; the number of the tasks is a division. A refused allocation ends at `handle_error` (`refused8`).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

public section

/-- A new block in front of a cut's that has none of its own. -/
theorem app_new {α : Type} (x : α) (A B C : List α) : x :: ([] ++ A ++ B ++ C) = [x] ++ A ++ B ++ C := rfl
theorem mem_new {α : Type} {b : α} {A B C : List α} (h : b ∈ A ++ B ++ C) : b ∈ [] ++ A ++ B ++ C := h

/-- A number of at least 1 and the carry of its comparison with 1. -/
theorem max_eval {n : Nat} (h0 : 0 < n) (h : n < 2 ^ 64) : BinOp.apply .add .W64 (BitVec.ofNat 64 n) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 n := by
  rw [ult_nat64 h (by decide), decide_eq_false (by omega)]
  exact add_nat64 n 0

theorem div_wide : recCode[1380]? = some (divDir .W64 .rcx) := by heavy_decide
theorem div_short : recCode[1386]? = some (divDir .W32 .rcx) := by heavy_decide

/-- The logarithm of the number of the blocks of a lane. -/
theorem block_eval : ∀ v < 25, 10 ≤ v → BinOp.apply .sub .W32 (BitVec.ofNat 64 v) (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 10)) = BitVec.ofNat 64 (v - 10) := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- A word of the frame holds what it holds. -/
theorem frame_self (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own st.data) (hS : recFrame ≤ S) {o : Nat} (ho : o + 8 ≤ recFrame) :
    FrWord m0 o (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 o) 8)).toNat st.data := word_self fun j hj ↦ by
  have hsl := slot_cases H hAr (F := recFrame) hS (o := o + j) (by omega)
  have := hk.stk_map H (hsl.2.2 (by omega))
  rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- Three words in a row; two. -/
theorem words3 {m : MachineData} {o x y z : Nat} (h0 : FrWord m0 o x m) (h1 : FrWord m0 (o + 8) y m) (h2 : FrWord m0 (o + 16) z m) : FrWords m0 o [x, y, z] m := fun
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | _ + 3, h => absurd h (by simp)

theorem words2 {m : MachineData} {o x y : Nat} (h0 : FrWord m0 o x m) (h1 : FrWord m0 (o + 8) y m) : FrWords m0 o [x, y] m := fun
  | 0, _ => h0
  | 1, _ => h1
  | _ + 2, h => absurd h (by simp)

/-- **The run ends at `handle_error`** after a refused allocation, from a cut where the register `r` holds the alignment. -/
theorem refused8 (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own st.data) {A : Cut2} {S0 : SState} {i1 : Nat} {r : Reg64}
    {jt : List (Nat × Nat)} {cuts : List Nat} (hw : run recCode jt cuts A.i A.S = some [⟨[], S0, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" i1⟩])
    (hrs : A.rs = [(17, recFrame + 16)] ∧ A.words = [] ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = []) (hregs : A.regs = [(.rsp, .ptr 0 8), (r, .lit 8)]) (h8 : reg st.data r = BitVec.ofNat 64 8) (hret : A.ret = i1)
    (hdi : S0.reg .rdi = some (.lit 8)) (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st) (stop : ∀ st', Reaches s0 st' → RefusedExit st' → R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrs
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] A g := by
    show A.rs.map _ = _
    rw [h1]
    rfl
  refine seg_walk H hS hp hk hw hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun p hp' ↦ ?_) (fun w hw ↦ absurd (h2 ▸ hw) List.not_mem_nil) (fun p hp' ↦ absurd (h3 ▸ hp') List.not_mem_nil)
    (fun p hp' ↦ absurd (h4 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (h5 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (h6 ▸ hp') List.not_mem_nil)
    ⟨by show (Host.addrOf (k + A.ret)).toBitVec = _; rw [hret], trivial⟩ hr ⟨fun st3 hl3 hr3 ↦ .done _ (stop st3 hr3 (.inl ⟨hl3.2.2.1, ?_⟩)), trivial⟩
  · rw [hregs] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h8)
  rw [show reg st3.data .rdi = _ from hl3.1.regs .rdi _ hdi]
  exact (show BitVec.ofNat 64 8 ≠ 0 by decide)

/-- **The division and the end of the chain**: `x` weights of `y` patterns, at either of the two divisions. -/
theorem pat_div (hp : Placed recCode k) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) {i x y : Nat} {w : Width}
    (hv : (i = 1380 ∧ w = .W64) ∨ (i = 1386 ∧ w = .W32)) (hx : x < 2 ^ w.bits) (hy : y < 2 ^ w.bits) (h0 : 0 < y) (hd : x % y = 0)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data) (rax : reg st.data .rax = BitVec.ofNat 64 x) (rcx : reg st.data .rcx = BitVec.ofNat 64 y) (rdx : reg st.data .rdx = 0)
    (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own (L ++ frOf [(0, 296, 304), (0, 408, 424)]) st'.data → FrSame m0 recFrame frN (frOf [(0, 296, 304), (0, 408, 424)]) st.data.dmem st'.data.dmem →
      reg st'.data .r14 = BitVec.ofNat 64 (x / y) → (∀ r ∈ [Reg64.r13, .r15, .rbp], reg st'.data r = reg st.data r) → (FrWords m0 400 [frA m0 752, frA m0 3136] st'.data ∧ FrWord m0 288 (frA m0 400) st'.data) →
      st'.pc = Host.addrOf (k + 1397) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  have hw : w = .W32 ∨ w = .W64 := hv.symm.imp (·.2) (·.2)
  have hw' : 2 ^ w.bits ≤ 2 ^ 64 := by rcases hw with rfl | rfl <;> decide
  obtain ⟨q1, q2⟩ := div_nat hw hx hy
  refine div_rem hp hw (i := i) (r := .rcx) (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [div_wide, div_short]) hpc rdx (fun h ↦ ?_) hr fun s2 p2 d2 f2 k2 sp2 a2 x2 r2 ↦ ?_
  · rw [rcx] at h
    have := low_nat hy hw
    rw [h] at this
    have h3 : (0 : BitVec w.bits).toNat = 0 := BitVec.toNat_zero
    omega
  rw [rax, rcx, q1] at a2
  rw [rax, rcx, q2, hd] at x2
  have M2 := hM.still H (by omega) d2 f2 sp2
  let g3 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (x / y), BitVec.ofNat 64 0]
  have hA3 : WideAt m0 recFrame [] (atP3 (i + 1)) g3 := rfl
  have hup : BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (x / y)) (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
    BitVec.ofNat 64 (x / y) := up_nat (q := x / y) (r := 0) (by decide)
  have hregs : ∀ p ∈ (atP3 (i + 1)).regs, p = (.rsp, .ptr 0 8) ∨ (∃ o : Nat, p.2 = .ptr 0 ((o + 8 : Nat) : Int) ∧ reg s2.data p.1 = fr m0 o) ∨ reg s2.data p.1 = p.2.eval ((atP3 (i + 1)).envAt k g3 s2.data) := fun q hq ↦ by
    simp only [atP3, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr a2)
    · exact .inr (.inr x2)
  -- What the leaf of either walk gives.
  have fin : ∀ (S3 : SState) (v14 : Sym), v14.eval ((atP3 (i + 1)).envAt k g3 s2.data) = BitVec.ofNat 64 (x / y) → S3.reg .r14 = some v14 → (∀ r ∈ [Reg64.r13, .r15, .rbp], S3.reg r = some (.reg r)) → S3.reg .rsp = some (.ptr 0 (8 : Nat)) →
      writesWithin S3 [(0, 296, 304), (0, 408, 424)] = true → (∀ p ∈ [(400, 752), (408, 3136), (288, 400)], hasWord (atP3 (i + 1)) S3 0 (p.1 + 8) (.ptr 0 ((p.2 + 8 : Nat) : Int)) = true) →
      ∀ s3, (Leaf.mk [] S3 (.at 1397)).Holds ((atP3 (i + 1)).envAt k g3 s2.data) k s3 → Reaches s0 s3 → Eventually (step1 Host.exe) R s3 := fun S3 v14 hv14 h14 hkeep hsp hww hwd s3 hl3 r3 ↦ by
    obtain ⟨M3, w3, g4, -⟩ := seg_leaf H hAr hS M2.kept hA3 ProverAsm.Whir.Rec.OpenFirst.extra_nil M2.sub hl3 (f' := recFrame) (o := 8) (lim := [(0, 296, 304), (0, 408, 424)]) hsp (by omega) hww fun q hq ↦ .inl (by revert q; decide)
    have pw3 : ∀ {o q : Nat}, (o, q) ∈ [(400, 752), (408, 3136), (288, 400)] → FrWord m0 o (frA m0 q) s3.data := fun h ↦ by have := w3 (hwd _ h); rwa [wide_ptr hA3 _] at this
    have f3 : FrSame m0 recFrame frN (frOf [(0, 296, 304), (0, 408, 424)]) st.data.dmem s3.data.dmem := by have := M3.frame; rwa [d2] at this
    refine cont s3 (M2.trans_keep M3) f3 ((g4 .r14 h14).trans hv14) (fun r hr ↦ (g4 r (hkeep r hr)).trans (k2 r (by revert r; decide) (by revert r; decide))) ⟨words2 (pw3 (by simp)) (pw3 (by simp)), pw3 (by simp)⟩ hl3.2.2 r3
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine seg_walk H hS hp M2.kept wP3 hA3 ProverAsm.Whir.Rec.OpenFirst.extra_nil p2 hregs (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial⟩ r2 ⟨fin _ _ ?_ rfl (by decide +kernel) rfl (by decide +kernel) (by decide +kernel), trivial⟩
    exact hup
  · refine seg_walk H hS hp M2.kept wP3b hA3 ProverAsm.Whir.Rec.OpenFirst.extra_nil p2 hregs (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial⟩ r2 ⟨fin _ _ ?_ rfl (by decide +kernel) rfl (by decide +kernel) (by decide +kernel), trivial⟩
    have e : UnOp.apply .trunc .W32 (BitVec.ofNat 64 (x / y)) = BitVec.ofNat 64 (x / y) := trunc_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)
    exact (congrArg (fun z ↦ BinOp.apply .sub .W64 (BinOp.apply .sub .W64 z _) _) e).trans hup

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k threads q q' : Nat} {st s0 : MachineState} {R : MachineState → Prop} {X own own1 : List (BitVec 64 × Nat)} {d1 : DataMem} {L : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The `Vec` of the rings' tables at another place** of the frame. -/
theorem LiftBase.at (h : LiftBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads q X m) (hw : ∀ x : BitVec 64, FrWords m0 q [a.B.terms.rings.length, x.toNat] m → FrWords m0 q' [a.B.terms.rings.length, x.toNat] m) :
    LiftBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads q' X m := by
  obtain ⟨x, hx, hxr⟩ := h.rings
  have e : ringsBlocks a m0 q' m = ringsBlocks a m0 q m := by
    obtain ⟨a1, a2⟩ := frWords2 hx
    obtain ⟨b1, b2⟩ := frWords2 (hw x hx)
    unfold ringsBlocks blkAt
    rw [← fr_off, ← fr_off, a1.2, a2.2, b1.2, b2.2]
  exact {
    base := by rw [e]; exact h.base
    more := h.more
    lanes := h.lanes
    rs := h.rs
    r13 := h.r13
    rings := ⟨x, hw x hx, hxr⟩
    size := h.size
    vars := h.vars }

/-- **From the allocated output to the end of the layout.** -/
theorem pat_rest (hp : Placed recCode k) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S) (hsh : TermsShape a.μ a.B.terms) {p : BitVec 64}
    (h : LiftBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 1504 [(p, 24 * a.weights)] st.data) (rax : reg st.data .rax = p) (h0 : p ≠ 0) (h8 : p.toNat % 8 = 0) (r15 : reg st.data .r15 = BitVec.ofNat 64 a.weights)
    (w256 : FrWord m0 256 a.B.terms.patterns.length st.data) (w280 : FrWord m0 280 (wordOf st.data.dmem (fr m0 1336) 8) st.data) (w560 : FrWord m0 560 a.nTerms st.data) (w1520 : FrWord m0 1520 a.B.terms.rings.length st.data)
    (hpc : st.pc = Host.addrOf (k + 1353)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1397) ∧ AtPatterns rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads st'.data ∧ Reaches s0 st') st := by
  have hrf : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hk := h.base.kept
  have hw58 : a.weights < 2 ^ 58 := hsh.small.1
  have hP0 := hsh.pats
  have hnb0 : 0 < a.B.terms.nBlocks := Nat.two_pow_pos _
  have hP58 : a.B.terms.patterns.length < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hnb0) hw58
  have hdiv : a.weights / a.B.terms.patterns.length = a.B.terms.nBlocks := Nat.mul_div_cancel _ hP0
  have hmod : a.weights % a.B.terms.patterns.length = 0 := Nat.mul_mod_left _ _
  have l280 : wordOf st.data.dmem (fr m0 1336) 8 < 2 ^ 64 := wordOf_lt _ _
  have l560 : a.nTerms < 2 ^ 64 := by rw [← w560.2]; exact wordOf_lt _ _
  have ec := max_eval hP0 (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [p, BitVec.ofNat 64 a.weights, BitVec.ofNat 64 a.B.terms.patterns.length, BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 1336) 8), BitVec.ofNat 64 a.nTerms]
  have hA : WideAt m0 recFrame [] atP2 g := rfl
  -- What the two leaves share.
  have fin : ∀ (i : Nat) (w : Width) (S1 : SState) (c : List (SBool × Bool)), (i = 1380 ∧ w = .W64) ∨ (i = 1386 ∧ w = .W32) → a.weights < 2 ^ w.bits → a.B.terms.patterns.length < 2 ^ w.bits →
      (∃ v, S1.reg .rax = some v ∧ v.eval (atP2.envAt k g st.data) = BitVec.ofNat 64 a.weights) → S1.reg .rcx = some (.bin .add .W64 (.var 20) (.ite (.cmp .ult .W64 (.var 20) (.lit 1)) (.lit 1) (.lit 0))) → S1.reg .rdx = some (.lit 0) → S1.reg .rbp = some (.var 18) →
      S1.reg .r15 = some (.var 19) → S1.reg .r13 = some (.reg .r13) → S1.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin S1 [(0, 760, 768), (0, 968, 992), (0, 3144, 3168)] = true →
      (∀ q ∈ [(3144, .var 18), (3152, .bin .add .W64 (.var 20) (.ite (.cmp .ult .W64 (.var 20) (.lit 1)) (.lit 1) (.lit 0))), (3160, .var 19), (968, .ptr 0 1200), (976, .var 21), (984, .var 22), (760, .ptr 0 968)], hasWord atP2 S1 0 q.1 q.2 = true) →
      ∀ s1, (Leaf.mk c S1 (.at i)).Holds (atP2.envAt k g st.data) k s1 → Reaches s0 s1 →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1397) ∧ AtPatterns rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads st'.data ∧ Reaches s0 st') s1 := by
    intro i w S1 c hv hx hy ⟨va, va1, va2⟩ hcx hdx hbp h15 h13 hsp hww hwd s1 hl r1
    obtain ⟨M1, w1, g1, -⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame) (o := 8) (lim := [(0, 760, 768), (0, 968, 992), (0, 3144, 3168)]) hsp (by omega) hww fun q hq ↦ .inl (by revert q; decide)
    have x3136 : FrWord m0 3136 p.toNat s1.data := w1 (o := 3136) (hwd (3144, .var 18) (by simp))
    have x3144 : FrWord m0 3144 a.B.terms.patterns.length s1.data := by
      have h1 : FrWord m0 3144 (BinOp.apply .add .W64 (BitVec.ofNat 64 a.B.terms.patterns.length) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 a.B.terms.patterns.length) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat s1.data := w1 (o := 3144) (hwd (3152, .bin .add .W64 (.var 20) (.ite (.cmp .ult .W64 (.var 20) (.lit 1)) (.lit 1) (.lit 0))) (by simp))
      rwa [ec, nat64 (by omega)] at h1
    have x3152 : FrWord m0 3152 a.weights s1.data := by
      have h1 : FrWord m0 3152 (BitVec.ofNat 64 a.weights).toNat s1.data := w1 (o := 3152) (hwd (3160, .var 19) (by simp))
      rwa [nat64 (by omega)] at h1
    have x960 : FrWord m0 960 (frA m0 1192) s1.data := by
      have h1 := w1 (o := 960) (hwd (968, .ptr 0 1200) (by simp))
      rwa [show (Sym.ptr 0 1200).eval (atP2.envAt k g st.data) = fr m0 1192 from wide_ptr hA 1192] at h1
    have x968 : FrWord m0 968 (wordOf st.data.dmem (fr m0 1336) 8) s1.data := by
      have h1 : FrWord m0 968 (BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 1336) 8)).toNat s1.data := w1 (o := 968) (hwd (976, .var 21) (by simp))
      rwa [nat64 l280] at h1
    have x976 : FrWord m0 976 a.nTerms s1.data := by
      have h1 : FrWord m0 976 (BitVec.ofNat 64 a.nTerms).toNat s1.data := w1 (o := 976) (hwd (984, .var 22) (by simp))
      rwa [nat64 l560] at h1
    have x752 : FrWord m0 752 (frA m0 960) s1.data := by
      have h1 := w1 (o := 752) (hwd (760, .ptr 0 968) (by simp))
      rwa [show (Sym.ptr 0 968).eval (atP2.envAt k g st.data) = fr m0 960 from wide_ptr hA 960] at h1
    refine pat_div hp H hAr hS hv hx hy hP0 hmod M1 ((g1 .rax va1).trans va2) ((g1 .rcx hcx).trans ec) (g1 .rdx hdx) hl.2.2 r1 fun s2 M2 f2 r14 hkp ⟨y400, y288⟩ p2 r2 ↦ .done _ ⟨p2, ?_, r2⟩
    have mv : ∀ {o x : Nat}, FrWord m0 o x s1.data → clear (frOf [(0, 296, 304), (0, 408, 424)]) o = true → o + 8 ≤ frN → FrWord m0 o x s2.data := fun hw hc ho ↦ f2.frWord hw hc ho
    have rbp : reg s2.data .rbp = p := (hkp _ (by simp)).trans (g1 .rbp hbp)
    have e1336 : wordOf s2.data.dmem (fr m0 1336) 8 = wordOf st.data.dmem (fr m0 1336) 8 := (M2.frame.fr (n := 8) (by decide) (by decide)).word
    exact {
      toLiftBase := h.keep M2 (by rw [rbp]) (fun b hb ↦ by rw [app_one]; exact List.mem_cons_of_mem _ hb) (by decide +kernel) (by decide) ((hkp _ (by simp)).trans ((g1 .r13 h13).trans h.r13))
      rbp := by rw [rbp]; exact ⟨h0, h8⟩
      r15 := (hkp _ (by simp)).trans (g1 .r15 h15)
      r14 := by rw [r14, hdiv]
      pats := M2.word w256 (by decide) (by decide)
      ringsLen := M2.word w1520 (by decide) (by decide)
      closure := by
        rw [e1336]
        exact ⟨words3 (mv x960 (by decide) (by decide)) (mv x968 (by decide) (by decide)) (mv x976 (by decide) (by decide)), mv x752 (by decide) (by decide)⟩
      chain := by
        rw [rbp, Nat.max_eq_left hP0]
        exact ⟨words3 (mv x3136 (by decide) (by decide)) (mv x3144 (by decide) (by decide)) (mv x3152 (by decide) (by decide)), y400, y288⟩ }
  refine seg_walk H hS hp hk wP2 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atP2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · exact .inr (.inr r15)
  · simp only [atP2, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 256 (BitVec.ofNat 64 _).toNat st.data; rw [nat64 (by omega)]; exact w256⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 280 (BitVec.ofNat 64 _).toNat st.data; rw [nat64 l280]; exact w280⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 560 (BitVec.ofNat 64 _).toNat st.data; rw [nat64 l560]; exact w560⟩⟩
  · exact absurd ((and_self64 p).symm.trans ((is_eq hl.2.1.1).mpr rfl)) h0
  · have h1 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 a.weights) (BitVec.ofNat 64 a.B.terms.patterns.length)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true :=
      (congrArg (fun z ↦ CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 a.weights) z) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0)) ec).symm.trans hl.2.1.1
    obtain ⟨b1, b2⟩ := short_nat (by omega) (by omega) h1
    refine fin 1386 .W32 _ _ (.inr ⟨rfl, rfl⟩) b1 b2 ⟨_, rfl, ?_⟩ rfl rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) s1 hl r1
    exact trunc_nat b1
  · exact fin 1380 .W64 _ _ (.inl ⟨rfl, rfl⟩) (by show a.weights < 2 ^ 64; omega) (by show _ < 2 ^ 64; omega) ⟨_, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) s1 hl r1

/-- **From directive 1333 to 1397**, or to the end of a refused allocation. -/
theorem lay_patterns (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms)
    (h : AtRings rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads st.data) (hpc : st.pc = Host.addrOf (k + 1333)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 1397) ∧ (∃ σ2, AtPatterns rt S σ T pool wp tb cell sc a m0 σ2 lines pb sp threads st'.data) ∧ Reaches s0 st') ∨ StageStop (recStage k) s0 st') st := by
  have hrf : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  have hk := h.base.kept
  obtain ⟨nP, eP⟩ : ∃ n, n = a.B.terms.patterns.length := ⟨_, rfl⟩
  have hP0 : 0 < nP := eP ▸ hsh.pats
  have hnb : a.B.terms.nBlocks = 2 ^ (a.laneVars - 10) := by rw [ProverAsm.Model.Whir.StackOpen.Terms.nBlocks, hsh.low, Z.terms.1]
  have hwe : a.weights = nP * 2 ^ (a.laneVars - 10) := by unfold RecArgs.weights; rw [hnb, ← eP, Nat.mul_comm]
  have hw58 : a.weights < 2 ^ 58 := hsh.small.1
  have hw0 : 0 < a.weights := by rw [hwe]; exact Nat.mul_pos hP0 (Nat.two_pow_pos _)
  have hP58 : nP < 2 ^ 58 := by rw [hwe] at hw58; exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hw58
  have esh : BinOp.apply .shl .W64 (BitVec.ofNat 64 nP) (BinOp.apply .sub .W32 (BitVec.ofNat 64 a.laneVars) (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 10))) = BitVec.ofNat 64 a.weights := by
    rw [block_eval _ (by omega) z1, shl_nat _ (by omega), hwe]
  have ebytes := (congrArg (fun z ↦ BinOp.apply .add .W64 (BinOp.apply .mul .W64 z (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 z (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))) esh).trans (bytes24 _)
  obtain ⟨x, hx, -⟩ := id h.rings
  obtain ⟨x1, x2⟩ := frWords2 hx
  have hrl : a.B.terms.rings.length = 1 := by obtain ⟨r, hr, -⟩ := hsh.ring; rw [hr]; rfl
  have hterms := terms_now hE h.base h.lanes.terms
  have w1256 : FrWord m0 1256 nP st.data := by
    have h1 := ProverAsm.Bus.X64.wordAt_of_usizeAt hterms.pats.1.2.2.1
    rw [off_off, ← fr_off] at h1
    exact eP ▸ h1
  have w536 : FrWord m0 536 ((2 ^ 63 - 1) / 24) st.data := h.base.words (536, _) (by simp [zeroWords1])
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 a.B.terms.rings.length, x, BitVec.ofNat 64 nP, BitVec.ofNat 64 a.laneVars, BitVec.ofNat 64 10, BitVec.ofNat 64 ((2 ^ 63 - 1) / 24), BitVec.ofNat 64 a.B.terms.rings.length]
  have hA : WideAt m0 recFrame [] atP1 g := rfl
  have nw : ∀ {o n : Nat}, n < 2 ^ 64 → FrWord m0 o n st.data → FrWord m0 o (BitVec.ofNat 64 n).toNat st.data := fun hn hw ↦ by rwa [nat64 hn]
  refine seg_walk H hS hp hk wP1 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ ?_) ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atP1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr h.rcx)
  · simp only [atP1, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw (by omega) x1⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, x2⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw (by omega) w1256⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw (by omega) h.vars⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw (by omega) (by have := h.row.2.2; rwa [hsh.low] at this)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, nw (by decide) w536⟩⟩
  · obtain rfl := List.mem_singleton.mp hq
    exact wide_aligned H hA (by decide) (by omega) (o := 1504) (by decide) (by decide)
  · refine absurd ((?_ : _ = false).symm.trans hl.2.1.1) (by decide)
    refine (congrArg (fun z ↦ !CmpOp.apply .ult .W64 z (BitVec.ofNat 64 ((2 ^ 63 - 1) / 24)) && !CmpOp.apply .eq .W64 z (BitVec.ofNat 64 ((2 ^ 63 - 1) / 24))) esh).trans ?_
    rw [ult_nat64 (by omega) (by decide), decide_eq_true (by omega)]
    rfl
  · refine absurd ((?_ : _ = false).symm.trans hl.2.1.1) (by decide)
    refine (congrArg (fun z ↦ CmpOp.apply .eq .W64 (BinOp.apply .and .W64 z z) (BitVec.ofNat 64 0)) ebytes).trans ?_
    rw [and_self64, eq_nat64 (by omega) (by decide), decide_eq_false_iff_not]
    omega
  obtain ⟨M1, w1, g1, -⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 264, 272), (0, 1512, 1536)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have hdi : (reg s1.data .rdi).toNat = 24 * a.weights := by
    rw [(g1 .rdi rfl).trans ebytes, nat64 (by omega)]
  have h15 : reg s1.data .r15 = BitVec.ofNat 64 a.weights := (g1 .r15 rfl).trans esh
  have wn : ∀ {o n : Nat}, n < 2 ^ 64 → FrWord m0 o (BitVec.ofNat 64 n).toNat s1.data → FrWord m0 o n s1.data := fun hn hw ↦ by rwa [nat64 hn] at hw
  have y0 : FrWord m0 1504 a.B.terms.rings.length s1.data := wn (by omega) (w1 (o := 1504) (v := .var 18) (by decide +kernel))
  have y1 : FrWord m0 1512 x.toNat s1.data := w1 (o := 1512) (v := .var 19) (by decide +kernel)
  have y2 : FrWord m0 1520 a.B.terms.rings.length s1.data := wn (by omega) (w1 (o := 1520) (v := .var 24) (by decide +kernel))
  have y3 : FrWord m0 256 nP s1.data := wn (by omega) (w1 (o := 256) (v := .var 20) (by decide +kernel))
  refine alloc_mid halloc H hAr hSr (i := 1352) (by heavy_decide) (Mid.start M1.kept) hl.2.2.1 hl.2.2.2 r1 (n := 24 * a.weights) (by omega) hdi (g1 .rsi rfl)
    (fun s2 σ2 M2 p2 a2 k2 r2 stop ↦ ?_) fun s2 σ2 M2 p2 a2 al2 no2 k2 r2 ↦ ?_
  · -- The allocation was refused.
    have r14 : reg s2.data .r14 = BitVec.ofNat 64 8 := (k2 .r14 rfl).trans (g1 .r14 rfl)
    have mw : ∀ o, o + 8 ≤ recFrame → FrWord m0 o (BitVec.ofNat 64 (wordOf s2.data.dmem (fr m0 o) 8)).toNat s2.data := fun o ho ↦ frame_self H hAr M2.kept (by omega) ho
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, reg s2.data .r15, BitVec.ofNat 64 (wordOf s2.data.dmem (fr m0 256) 8), BitVec.ofNat 64 (wordOf s2.data.dmem (fr m0 280) 8), BitVec.ofNat 64 (wordOf s2.data.dmem (fr m0 560) 8)]
    have hA2 : WideAt m0 recFrame [] atP2 g2 := rfl
    refine seg_walk H hS hp M2.kept wP2 hA2 ProverAsm.Whir.Rec.OpenFirst.extra_nil p2 (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ (.refl _) ⟨fun s3 hl3 r3 ↦ ?_, fun s3 hl3 _ ↦ ?_, fun s3 hl3 _ ↦ ?_, trivial⟩
    · simp only [atP2, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr a2)
      · exact .inr (.inr rfl)
    · simp only [atP2, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, by decide, mw 256 (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, mw 280 (by decide)⟩⟩
      · exact ⟨rfl, .inl ⟨rfl, by decide, mw 560 (by decide)⟩⟩
    · obtain ⟨M3, -, g3, -⟩ := seg_leaf H hAr hS M2.kept hA2 ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl3 (f' := recFrame) (o := 8) (lim := []) rfl (by omega) (by decide +kernel) fun q hq ↦ absurd hq List.not_mem_nil
      exact refused8 H hS hp M3.kept wPE ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ((g3 .r14 rfl).trans r14) rfl rfl hl3.2.2 r3 fun st' h1 h2 ↦ .inr (stop st' h1 h2)
    · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (0 : BitVec 64) 0) (BitVec.ofNat 64 0) = false from hl3.2.1.2.1) (by decide)
    · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (0 : BitVec 64) 0) (BitVec.ofNat 64 0) = false from hl3.2.1.2.1) (by decide)
  have M := M1.trans_keep M2
  have mv1 : ∀ {o x : Nat}, FrWord m0 o x s1.data → o + 8 ≤ frN → FrWord m0 o x s2.data := fun hw ho ↦ M2.frame.frWord hw rfl ho
  have r13 : reg s2.data .r13 = tb + addrOf inTaskDtpoffLabel := (k2 .r13 rfl).trans ((g1 .r13 rfl).trans h.r13)
  have e1336 : wordOf s2.data.dmem (fr m0 1336) 8 = wordOf st.data.dmem (fr m0 1336) 8 := (M.frame.fr (n := 8) (by decide) (by decide)).word
  have B := (h.toLiftBase.keep (X' := [(reg s2.data .rax, 24 * a.weights)]) M (app_new _ _ _ _) (fun b hb ↦ mem_new hb) (by decide +kernel) (by decide) r13).at (q' := 1504) fun x' hx' ↦
    words2 (mv1 y0 (by decide)) ((show x.toNat = x'.toNat from (M.word x2 (by decide) (by decide)).2.symm.trans (frWords2 hx').2.2) ▸ mv1 y1 (by decide))
  have v280 : FrWord m0 280 (wordOf s2.data.dmem (fr m0 1336) 8) s2.data := by
    rw [e1336]
    exact M.word h.row.1 (by decide) (by decide)
  have v560 : FrWord m0 560 a.nTerms s2.data := M.word h.row.2.1 (by decide) (by decide)
  have v256 : FrWord m0 256 a.B.terms.patterns.length s2.data := eP ▸ mv1 y3 (by decide)
  have v1520 : FrWord m0 1520 a.B.terms.rings.length s2.data := mv1 y2 (by decide)
  refine (pat_rest hp hE hI htb hS hsh B rfl a2 al2 ((k2 .r15 rfl).trans h15) v256 v280 v560 v1520 p2 r2).mono
    fun st' h ↦ .inl ⟨h.1, ⟨σ2, h.2.1⟩, h.2.2⟩

end

#guard_axioms refused8
#guard_axioms pat_div
#guard_axioms pat_rest
#guard_axioms lay_patterns

end

end ProverAsm.Whir.Rec.Zero
