module

public import ProverAsm.Whir.Rec.Zero.PatternsJob
public import ProverAsm.Whir.Rec.Zero.LayWalks
import all ProverAsm.Whir.Rec.Zero.LayWalks
import ProverAsm.Whir.Rec.Zero.BlocksJob
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Weights.FoldCalls
import ProverAsm.Whir.Rec.Weights.GlueChunks
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# The layout of the lifted weight's job (x86-64)

`lay_blocks`: from the patterns' weights (directive 1533, `AtWeights`) to directive 1593 (`AtBlocks`): the code allocates the lifted weight by `malloc`, and lays out the closure and the chain of pointers; the number of
the tasks is a division. A refused `malloc` ends at `handle_error`. `malloc_mid`: a call of `malloc` over a stretch.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

public section

/-- A new block in front of a cut's. -/
theorem app_cons {α : Type} (x y : α) (A B C : List α) : x :: ([y] ++ A ++ B ++ C) = [x, y] ++ A ++ B ++ C := rfl
theorem app_one {α : Type} (y : α) (A B C : List α) : [y] ++ A ++ B ++ C = y :: (A ++ B ++ C) := rfl

theorem div_at : recCode[1583]? = some (divDir .W32 .rcx) := by heavy_decide

/-- **The values of the walks**, for the logarithm `v` of a lane's length. -/
theorem lay_eval : ∀ v < 25, 10 ≤ v →
    BinOp.apply .and .W32 (BitVec.ofNat 64 v) (BitVec.ofNat 64 63) = BitVec.ofNat 64 v ∧
    BinOp.apply .shl .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 v) = BitVec.ofNat 64 (24 * 2 ^ v) ∧
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 58) && !CmpOp.apply .eq .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 58)) = false ∧
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 v) = BitVec.ofNat 64 (2 ^ v) ∧
    CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 (2 ^ v)) (BitVec.ofNat 64 1024)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true ∧
    udivW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (2 ^ v))) (BitVec.ofNat 64 1024) = BitVec.ofNat 64 (2 ^ (v - 10)) ∧
    umodW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (2 ^ v))) (BitVec.ofNat 64 1024) = BitVec.ofNat 64 0 ∧
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (2 ^ (v - 10)))) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (2 ^ (v - 10)) := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- **A call of `malloc`** at directive `i`, for `n` bytes, at least 8. -/
theorem malloc_mid (hmal : MallocSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S) {i : Nat}
    (hi : (i, some "malloc@GOTPCREL") ∈ callsIn recCode 0 recCode.length)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hpc : st.pc = Kraken.label! "malloc") (hret : retOf st.data = Host.addrOf (k + (i + 1)))
    (hr : Reaches s0 st) {n : Nat} (hn : 8 ≤ n) (hdi : (reg st.data .rdi).toNat = n)
    (refused : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines own L st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax = 0 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → (∀ st'', Reaches st' st'' → RefusedExit st'' → StageStop (recStage k) s0 st'') → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines ((reg st'.data .rax, n) :: own) L st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax ≠ 0 →
      (reg st'.data .rax).toNat % 8 = 0 → (reg st'.data .rax, n) ∉ own → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  refine lib_step (hmal σ') hpc ⟨hk.rtPre H (by omega) hSr, by rw [hdi]; omega, hk.rule H (by decide) (by omega)⟩ hr fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdi] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk (by decide) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk.rsp hsp2)
  have hf := hM.frame.trans hf2
  rw [List.append_nil] at hf
  have hs := hM.same.trans (hs2.sub fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb))
  have hps : ∀ q, InRange ps proverStateBytes q → st2.data.dmem.get? q = d1.get? q := fun q hq ↦ (hs2 _ List.mem_cons_self q hq).trans (hM.state q hq)
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, hal8, hno, hk2⟩
  · exact refused st2 σ2 ⟨⟨hk2, hf, hs, hM.sub⟩, hps⟩ (hpc2.trans hret) h0 hsv2 hr2 fun st'' h1 h2 ↦ rec_lib (fails := (· = 0)) hi rfl hr hpc hret hr12 hpc2 hsp2 h0 h1 h2
  · exact cont st2 σ2 ⟨⟨hk2, hf, hs, fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb)⟩, hps⟩ (hpc2.trans hret) h0 (hal8 3 (by decide) hn) hno hsv2 hr2

/-- **The run ends at `handle_error`** after a refused allocation, from a cut whose walk calls it. -/
theorem refused_walk (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own st.data) {A : Cut2} {S0 : SState} {i1 : Nat}
    {jt : List (Nat × Nat)} {cuts : List Nat} (hw : run recCode jt cuts A.i A.S = some [⟨[], S0, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" i1⟩])
    (hrs : A.rs = [(17, recFrame + 16)] ∧ A.words = [] ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = []) (hregs : A.regs = [(.rsp, .ptr 0 8)]) (hret : A.ret = i1) (hdi : S0.reg .rdi = some (.lit 8))
    (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st) (stop : ∀ st', Reaches s0 st' → RefusedExit st' → R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrs
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] A g := by
    show A.rs.map _ = _
    rw [h1]
    rfl
  refine seg_walk H hS hp hk hw hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun p hp' ↦ .inl (List.mem_singleton.mp (hregs ▸ hp'))) (fun w hw ↦ absurd (h2 ▸ hw) List.not_mem_nil) (fun p hp' ↦ absurd (h3 ▸ hp') List.not_mem_nil)
    (fun p hp' ↦ absurd (h4 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (h5 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (h6 ▸ hp') List.not_mem_nil)
    ⟨by show (Host.addrOf (k + A.ret)).toBitVec = _; rw [hret], trivial⟩ hr ⟨fun st3 hl3 hr3 ↦ .done _ (stop st3 hr3 (.inl ⟨hl3.2.2.1, ?_⟩)), trivial⟩
  rw [show reg st3.data .rdi = _ from hl3.1.regs .rdi _ hdi]
  exact (show BitVec.ofNat 64 8 ≠ 0 by decide)

/-- **A division**, its remainder too. -/
theorem div_rem (hp : Placed recCode k) {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} {i : Nat} (hi : recCode[i]? = some (divDir w r)) (hpc : st.pc = Host.addrOf (k + i)) (hdx : reg st.data .rdx = 0)
    (hne : low w (reg st.data r) ≠ 0) (hr : Reaches s0 st) (cont : ∀ st', st'.pc = Host.addrOf (k + (i + 1)) → st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → (∀ r, r ≠ .rax → r ≠ .rdx → reg st'.data r = reg st.data r) →
      rspOf st'.data = rspOf st.data → reg st'.data .rax = udivW w (reg st.data .rax) (reg st.data r) → reg st'.data .rdx = umodW w (reg st.data .rax) (reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  let qr : Nat → BitVec 64 := fun j ↦ if j = 0 then udivW w (reg m .rax) (reg m r) else umodW w (reg m .rax) (reg m r)
  have hm : Match (Env.ofMachine m [] qr 0) (init []) m := match_ofMachine trivial trivial trivial trivial trivial
  have h := step_div hw (i := 0) (j := 1) (placed_infix hp hi) hm (by rw [show m.regs.get64 .rdx = 0 from hdx]; rcases hw with rfl | rfl <;> rfl) hne rfl rfl
  refine (eventually_reaches h).bind fun s ⟨⟨h1, h2⟩, hr'⟩ ↦ ?_
  have hk : ∀ r, r ≠ .rax → r ≠ .rdx → (afterDiv 0 1 (init [])).reg r = some (.reg r) := by intro r h h'; cases r <;> first | rfl | exact absurd rfl h | exact absurd rfl h'
  exact cont s h1 (h2.dmem_eq (Env.wf_nil _ _ _) rfl) h2.df (fun r hr hr' ↦ h2.regs r _ (hk r hr hr')) (h2.regs .rsp (.reg .rsp) rfl) (h2.regs .rax (.var 0) rfl) (h2.regs .rdx (.var 1) rfl) (hr.trans hr')

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k threads : Nat} {st s0 : MachineState} {R : MachineState → Prop} {own own1 : List (BitVec 64 × Nat)} {d1 : DataMem} {L : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- The ranges of the frame that the layout writes after the call. -/
@[expose] def limL : List (Nat × Nat × Nat) := [(0, 144, 152), (0, 472, 480), (0, 968, 992), (0, 3144, 3184)]

/-- **From the allocated output to the end of the layout.** -/
theorem lay_rest (hp : Placed recCode k) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8) (hS : recFrame + 8 ≤ S) {v : Nat} (h10 : 10 ≤ v) (h25 : v < 25) {p : BitVec 64}
    (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 recFrame σ' lines own L st.data) (rax : reg st.data .rax = p) (h0 : p ≠ 0) (r14 : reg st.data .r14 = BitVec.ofNat 64 v) (w336 : FrWord m0 336 1024 st.data)
    (hpc : st.pc = Host.addrOf (k + 1546)) (hr : Reaches s0 st)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1 recFrame σ' lines own (L ++ frOf limL ++ frOf [(0, 296, 312), (0, 760, 768)]) st'.data → FrSame m0 recFrame frN (frOf limL ++ frOf [(0, 296, 312), (0, 760, 768)]) st.data.dmem st'.data.dmem →
      reg st'.data .rbx = BitVec.ofNat 64 (2 ^ v) → reg st'.data .r14 = BitVec.ofNat 64 (2 ^ (v - 10)) → reg st'.data .r13 = reg st.data .r13 → FrWord m0 464 p.toNat st'.data →
      (FrWords m0 3136 [frA m0 1192, frA m0 1680, frA m0 256, frA m0 1504, frA m0 336] st'.data ∧ FrWord m0 136 (frA m0 3136) st'.data) → (FrWords m0 960 [p.toNat, 1024, 2 ^ v] st'.data ∧ FrWords m0 288 [frA m0 136, frA m0 960] st'.data ∧ FrWord m0 752 (frA m0 288) st'.data) →
      st'.pc = Host.addrOf (k + 1593) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  obtain ⟨-, -, -, e4, e5, e6, e7, e8⟩ := lay_eval v h25 h10
  have hv24 : 2 ^ v < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [p, BitVec.ofNat 64 v, BitVec.ofNat 64 1024]
  have hA : WideAt m0 recFrame [] atL2 g := rfl
  refine seg_walk H hS hp hM.kept wL2 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
  · simp only [atL2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · exact .inr (.inr r14)
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, w336⟩⟩
  · exact absurd (BitVec.and_self.symm.trans ((is_eq hl.2.1.1).mpr rfl)) h0
  · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 1024) (BitVec.ofNat 64 1024)) (BitVec.ofNat 64 0) = true from hl.2.1.1) (by decide)
  · obtain ⟨M1, w1, g1, q1⟩ := seg_leaf H hAr hS hM.kept hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hM.sub hl (f' := recFrame) (o := 8) (lim := limL) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
    have pw1 : ∀ {o q : Nat}, hasWord atL2 wL2.S2 0 (o + 8) (.ptr 0 ((q + 8 : Nat) : Int)) = true → FrWord m0 o (frA m0 q) s1.data := fun h ↦ by have := w1 h; rwa [wide_ptr hA _] at this
    have ebx : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 v) = BitVec.ofNat 64 (2 ^ v) := e4
    have x976 : FrWord m0 976 (2 ^ v) s1.data := by
      have h1 : FrWord m0 976 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 v)).toNat s1.data := w1 (o := 976) (v := .bin .shl .W64 (.lit 1) (.var 19)) (by decide +kernel)
      rwa [ebx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv24] at h1
    have a1 : reg s1.data .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 (2 ^ v)) := by
      have h1 : reg s1.data .rax = UnOp.apply .trunc .W32 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 v)) := g1 .rax rfl
      rwa [ebx] at h1
    have c1 : reg s1.data .rcx = BitVec.ofNat 64 1024 := g1 .rcx rfl
    have b1 : reg s1.data .rbx = BitVec.ofNat 64 (2 ^ v) := (g1 .rbx rfl).trans ebx
    refine div_rem hp (.inl rfl) (i := 1583) (r := .rcx) div_at hl.2.2 (g1 .rdx rfl) (by rw [c1]; decide) r1 fun s2 p2 d2 f2 k2 sp2 a2 x2 r2 ↦ ?_
    rw [a1, c1, e6] at a2
    rw [a1, c1, e7] at x2
    have M2 := (hM.trans_keep M1).still H (by omega) d2 f2 sp2
    have i2 : reg s2.data .rsi = fr m0 136 := (k2 .rsi (by decide) (by decide)).trans (q1 .rsi (o := 136) rfl)
    let g3 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (2 ^ (v - 10)), BitVec.ofNat 64 0]
    have hA3 : WideAt m0 recFrame [] (atL3 1584) g3 := rfl
    refine seg_walk H hS hp M2.kept wL3b hA3 ProverAsm.Whir.Rec.OpenFirst.extra_nil p2 (fun q hq ↦ ?_) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial⟩ r2 ⟨fun s3 hl3 r3 ↦ ?_, trivial⟩
    · simp only [atL3, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr a2)
      · exact .inr (.inr x2)
      · exact .inr (.inl ⟨136, rfl, i2⟩)
    obtain ⟨M3, w3, g4, -⟩ := seg_leaf H hAr hS M2.kept hA3 ProverAsm.Whir.Rec.OpenFirst.extra_nil M2.sub hl3 (f' := recFrame) (o := 8) (lim := [(0, 296, 312), (0, 760, 768)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
    have pw3 : ∀ {o q : Nat}, hasWord (atL3 1584) wL3b.S0 0 (o + 8) (.ptr 0 ((q + 8 : Nat) : Int)) = true → FrWord m0 o (frA m0 q) s3.data := fun h ↦ by have := w3 h; rwa [wide_ptr hA3 _] at this
    have f3 : FrSame m0 recFrame frN (frOf [(0, 296, 312), (0, 760, 768)]) s1.data.dmem s3.data.dmem := by have := M3.frame; rwa [d2] at this
    have mv : ∀ {o x : Nat}, FrWord m0 o x s1.data → clear (frOf [(0, 296, 312), (0, 760, 768)]) o = true → o + 8 ≤ frN → FrWord m0 o x s3.data := fun h hc ho ↦ f3.frWord h hc ho
    have x464 : FrWord m0 464 p.toNat s1.data := w1 (o := 464) (v := .var 18) (by decide +kernel)
    have x960 : FrWord m0 960 p.toNat s1.data := w1 (o := 960) (v := .var 18) (by decide +kernel)
    have x968 : FrWord m0 968 1024 s1.data := w1 (o := 968) (v := .var 20) (by decide +kernel)
    have r14' : reg s3.data .r14 = BitVec.ofNat 64 (2 ^ (v - 10)) := (g4 .r14 rfl).trans e8
    refine cont s3 (M2.trans_keep M3) (M1.frame.trans f3) ((g4 .rbx rfl).trans ((k2 .rbx (by decide) (by decide)).trans b1)) r14' ((g4 .r13 rfl).trans ((k2 .r13 (by decide) (by decide)).trans (g1 .r13 rfl))) (mv x464 (by decide) (by decide)) ⟨fun i hi ↦ ?_, ?_⟩ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩ hl3.2.2 r3
    · have hi : i < 5 := hi
      have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases e with rfl | rfl | rfl | rfl | rfl
      · exact mv (pw1 (o := 3136) (q := 1192) (by decide +kernel)) (by decide) (by decide)
      · exact mv (pw1 (o := 3144) (q := 1680) (by decide +kernel)) (by decide) (by decide)
      · exact mv (pw1 (o := 3152) (q := 256) (by decide +kernel)) (by decide) (by decide)
      · exact mv (pw1 (o := 3160) (q := 1504) (by decide +kernel)) (by decide) (by decide)
      · exact mv (pw1 (o := 3168) (q := 336) (by decide +kernel)) (by decide) (by decide)
    · exact mv (pw1 (o := 136) (q := 3136) (by decide +kernel)) (by decide) (by decide)
    · have hi : i < 3 := hi
      have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases e with rfl | rfl | rfl
      · exact mv x960 (by decide) (by decide)
      · exact mv x968 (by decide) (by decide)
      · exact mv x976 (by decide) (by decide)
    · have hi : i < 2 := hi
      have e : i = 0 ∨ i = 1 := by omega
      rcases e with rfl | rfl
      · exact pw3 (o := 288) (q := 136) (by decide +kernel)
      · exact pw3 (o := 296) (q := 960) (by decide +kernel)
    · exact pw3 (o := 752) (q := 288) (by decide +kernel)
  · have h1 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 v)) (BitVec.ofNat 64 1024)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = false := hl.2.1.1
    rw [e4, e5] at h1
    exact absurd h1 (by decide)

/-- **From a refused `malloc` to its end.** -/
theorem lay_refused (hp : Placed recCode k) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8) (hS : recFrame + 8 ≤ S) {v : Nat} (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines own st.data)
    (rax : reg st.data .rax = 0) (r14 : reg st.data .r14 = BitVec.ofNat 64 v) (w336 : FrWord m0 336 1024 st.data) (hpc : st.pc = Host.addrOf (k + 1546)) (stop : ∀ st', Reaches st st' → RefusedExit st' → R st') : Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  let g2 := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, BitVec.ofNat 64 v, BitVec.ofNat 64 1024]
  have hA2 : WideAt m0 recFrame [] atL2 g2 := rfl
  refine seg_walk H hS hp hk wL2 hA2 ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, trivial, trivial, trivial, trivial⟩ (.refl _) ⟨fun s3 hl3 r3 ↦ ?_, fun s3 hl3 _ ↦ ?_, fun s3 hl3 _ ↦ ?_, fun s3 hl3 _ ↦ ?_, trivial⟩
  · simp only [atL2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rax)
    · exact .inr (.inr r14)
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, w336⟩⟩
  · obtain ⟨M3, -, -, -⟩ := seg_leaf H hAr hS hk hA2 ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl3 (f' := recFrame) (o := 8) (lim := [(0, 472, 480)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
    exact refused_walk H hS hp M3.kept wLE ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hl3.2.2 r3 stop
  · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 1024) (BitVec.ofNat 64 1024)) (BitVec.ofNat 64 0) = true from hl3.2.1.1) (by decide)
  · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (0 : BitVec 64) 0) (BitVec.ofNat 64 0) = false from hl3.2.1.2.2.1) (by decide)
  · exact absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (0 : BitVec 64) 0) (BitVec.ofNat 64 0) = false from hl3.2.1.2.2.1) (by decide)

/-- **From directive 1533 to 1593**, or to the end of a refused `malloc`. -/
theorem lay_blocks (hp : Placed recCode k) (hmal : MallocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms)
    (h : AtWeights rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads st.data) (hpc : st.pc = Host.addrOf (k + 1533)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 1593) ∧ (∃ σ2 w, AtBlocks rt S σ T pool wp tb cell sc a m0 σ2 lines pb sp threads w (reg st.data .rbp) st'.data) ∧ Reaches s0 st') ∨ StageStop (recStage k) s0 st') st := by
  have hrf : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨z1, z2, -⟩ := Z.mu
  obtain ⟨e1, e2, e3, -⟩ := lay_eval a.laneVars (by omega) z1
  have hn24 : 2 ^ a.laneVars ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) z2
  have hw58 : a.weights < 2 ^ 58 := hsh.small.1
  have w336 : FrWord m0 336 1024 st.data := by have := h.size; rw [hsh.low] at this; exact this
  have w208 : FrWord m0 208 a.laneVars st.data := h.vars
  have n64 : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun hn ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hk := h.base.kept
  obtain ⟨hE0, hgw⟩ := got_region H hk (l := "malloc") (by decide)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "malloc", BitVec.ofNat 64 a.laneVars, reg st.data .rbp, BitVec.ofNat 64 a.weights]
  have hA : WideAt m0 recFrame [(gotAddr "malloc", 8)] atL1 g := rfl
  have M0 := Mid.start hk
  refine seg_walk H hS hp hk wL1 hA hE0 hpc (fun q hq ↦ ?_) (fun w' hw' ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atL1, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr rfl)
    · exact .inr (.inr h.r15)
  · simp only [atL1, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 208 (BitVec.ofNat 64 a.laneVars).toNat st.data; rw [n64 (by omega)]; exact w208⟩⟩
    · exact ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩
  · obtain rfl := List.mem_singleton.mp hq
    exact ⟨0, _, rfl, rfl, rfl⟩
  · have h1 : (!CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 a.laneVars) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 58) && !CmpOp.apply .eq .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 a.laneVars) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 58)) = true := hl.2.1.1
    rw [e1, e3] at h1
    exact absurd h1 (by decide)
  obtain ⟨M1, w1, g1, -⟩ := seg_leaf H hAr hS hk hA hE0 (fun _ hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 1688, 1712)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have hdi : (reg s1.data .rdi).toNat = 24 * 2 ^ a.laneVars := by
    have h1 : reg s1.data .rdi = BinOp.apply .shl .W64 (BitVec.ofNat 64 24) (BinOp.apply .and .W32 (BitVec.ofNat 64 a.laneVars) (BitVec.ofNat 64 63)) := g1 .rdi rfl
    rw [h1, e1, e2, n64 (by omega)]
  have h14 : reg s1.data .r14 = BitVec.ofNat 64 a.laneVars := by
    have h1 : reg s1.data .r14 = BinOp.apply .and .W32 (BitVec.ofNat 64 a.laneVars) (BitVec.ofNat 64 63) := g1 .r14 rfl
    rw [h1, e1]
  have y0 : FrWord m0 1680 a.weights s1.data := by
    have h1 : FrWord m0 1680 (BitVec.ofNat 64 a.weights).toNat s1.data := w1 (o := 1680) (v := .var 21) (by decide +kernel)
    rwa [n64 (by omega)] at h1
  have y1 : FrWord m0 1688 (reg st.data .rbp).toNat s1.data := w1 (o := 1688) (v := .var 20) (by decide +kernel)
  have y2 : FrWord m0 1696 a.weights s1.data := by
    have h1 : FrWord m0 1696 (BitVec.ofNat 64 a.weights).toNat s1.data := w1 (o := 1696) (v := .var 21) (by decide +kernel)
    rwa [n64 (by omega)] at h1
  refine malloc_mid hmal H hAr hSr (i := 1545) (by heavy_decide) (Mid.start M1.kept) hl.2.2.1 hl.2.2.2 r1 (n := 24 * 2 ^ a.laneVars) (by have := Nat.two_pow_pos a.laneVars; omega) hdi
    (fun s2 σ2 M2 p2 a2 k2 r2 stop ↦ ?_) fun s2 σ2 M2 p2 a2 al2 no2 k2 r2 ↦ ?_
  · -- The allocation was refused.
    have w336' : FrWord m0 336 1024 s2.data := M2.frame.frWord (M1.frame.frWord w336 (by decide) (by decide)) rfl (by decide)
    exact lay_refused hp H hAr hS M2.kept a2 ((k2 .r14 rfl).trans h14) w336' p2 fun st' h1 h2 ↦ .inr (stop st' h1 h2)
  have w336' : FrWord m0 336 1024 s2.data := M2.frame.frWord (M1.frame.frWord w336 (by decide) (by decide)) rfl (by decide)
  have f12 := M1.frame.trans M2.frame
  refine lay_rest hp H hAr hS z1 (by omega) (M1.trans_keep M2) rfl a2 ((k2 .r14 rfl).trans h14) w336' p2 r2 fun s3 M3 f3 b3 r14' r13' x464 xc xh p3 r3 ↦ .done _ (.inl ⟨p3, ⟨σ2, reg s2.data .rax, ?_⟩, r3⟩)
  have mv : ∀ {o x : Nat}, FrWord m0 o x s1.data → clear (frOf limL ++ frOf [(0, 296, 312), (0, 760, 768)]) o = true → o + 8 ≤ frN → FrWord m0 o x s3.data := fun hw hc ho ↦ f3.frWord (M2.frame.frWord hw rfl ho) hc ho
  have hr13 : reg s3.data .r13 = tb + addrOf inTaskDtpoffLabel := r13'.trans ((k2 .r13 rfl).trans ((g1 .r13 rfl).trans h.r13))
  have mem : ∀ b ∈ ringsBlocks a m0 1504 st.data ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks), b ∈ [(reg st.data .rbp, 24 * a.weights)] ++ ringsBlocks a m0 1504 st.data ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks) :=
    fun b hb ↦ by rw [app_one]; exact List.mem_cons_of_mem _ hb
  have hgl : 24 * (a.B.terms.patternWeights (lastRow a threads)).toList.length ≤ 24 * a.weights := by
    rw [Array.length_toList, ProverAsm.Model.Whir.StackOpen.size_patternWeights]
    unfold RecArgs.weights
    exact Nat.le_refl _
  exact {
    toLiftBase := h.toLiftBase.keep M3 (app_cons _ _ _ _ _) mem (by decide +kernel) (by decide) hr13
    ptrs := ⟨⟨a2, al2⟩, h.rbp⟩
    rbx := b3
    r14 := r14'.trans (by rw [ProverAsm.Model.Whir.StackOpen.Terms.nBlocks, hsh.low, Z.terms.1])
    out := x464
    pats := M3.word h.pats (by decide) (by decide)
    ringsLen := M3.word h.ringsLen (by decide) (by decide)
    gs := fun i hi ↦ by
      have hi : i < 3 := hi
      have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases e with rfl | rfl | rfl
      · exact mv y0 (by decide) (by decide)
      · exact mv y1 (by decide) (by decide)
      · exact mv y2 (by decide) (by decide)
    weights := (Eqs.ofOwn M3.same (.inr ⟨(reg st.data .rbp, 24 * a.weights), by rw [app_one]; exact List.mem_cons_self, rfl, hgl⟩)).es h.weights
    closure := xc
    chain := by rw [hsh.low]; exact xh
  }

end

#guard_axioms malloc_mid
#guard_axioms lay_rest
#guard_axioms lay_blocks

end

end ProverAsm.Whir.Rec.Zero
