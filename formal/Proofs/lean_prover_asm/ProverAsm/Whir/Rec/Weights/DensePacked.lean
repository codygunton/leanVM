module

public import ProverAsm.Whir.Rec.Weights.DenseJobs
public import ProverAsm.Whir.Rec.Weights.DenseModel
public import ProverAsm.Whir.Rec.Weights.DenseJobWalks
public import ProverAsm.Whir.Open.Calls.Memalign
import all ProverAsm.Whir.Rec.Weights.DenseJobWalks
import ProverAsm.Whir.Rec.Weights.SegTac
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Weights.DenseLow
import ProverAsm.Whir.Rec.Weights.DenseRoomCalls
import ProverAsm.Whir.Rec.Commit.SlotsBlock
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the packed weights (x86-64)

- `packs_room`: from directive 5434 to directive 5890 the code takes the buffer of the packs, or ends at the refused allocation.
- `packs_env`: from there to directive 5921, the environment of the job and the number of its chunks.
- `packs_made`: from directive 5434 to directive 6059, where the buffer holds the weights times the high tensors, by eights.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open ProverAsm.Whir.Open (itAt Lead)
open ProverX64V3Clmul.Whir.InduceBasis (PacksAt)
open ProverX64V3Clmul.Whir.InducePacked (inducePackedJob inducePackedLabel inducePacked_run inducePacked_alone inducePacked_new)
open ProverX64V3Clmul.Whir.FnDisp (tasks)
open ProverAsm.Commit.X64.Keep (add_nat ult_nat eq_nat)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the code writes from 5434 to 5921, from 5890 to there, and from 5434 to 6059. -/
def packE : List (Nat × Nat) := [(640, 648), (952, 960), (1168, 1192), (3136, 3176)]
def envL : List (Nat × Nat) := [(640, 648), (1168, 1192), (3136, 3176)]
def packL : List (Nat × Nat) := [(16, 24), (48, 52), (376, 392), (608, 616), (640, 648), (952, 960), (1168, 1192), (3136, 3176)]

end

public section

theorem shr_three : ∀ g < 126, BinOp.apply .shr .W64 (BitVec.ofNat 64 (g * 8)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 g := by decide +kernel

theorem hi_zero : ∀ g < 126, ∀ h < 16, CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 (g * 2 ^ h)) (BitVec.ofNat 64 g)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := by decide +kernel

theorem trunc_small {x : Nat} (h : x < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem count_word : ∀ h < 16, BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (2 ^ h))) 18446744073709551615#64) 1#64 = BitVec.ofNat 64 (2 ^ h) := by decide +kernel

theorem site_packs : (5453, some (gotLabel "posix_memalign")) ∈ callsIn recCode 0 recCode.length := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k kg : Nat} {st s0 : MachineState}

/-- **A division** of the recursive prover's code at directive `i`, with its rest. -/
theorem div_rest (hp : Placed recCode k) {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} {i : Nat} (hi : recCode[i]? = some (divDir w r)) (hpc : st.pc = Host.addrOf (k + i)) (hdx : reg st.data .rdx = 0)
    (hne : low w (reg st.data r) ≠ 0) (hr : Reaches s0 st) {R : MachineState → Prop} (cont : ∀ st', st'.pc = Host.addrOf (k + (i + 1)) → st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      rspOf st'.data = rspOf st.data → reg st'.data .rax = udivW w (reg st.data .rax) (reg st.data r) → reg st'.data .rdx = umodW w (reg st.data .rax) (reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  let qr : Nat → BitVec 64 := fun j ↦ if j = 0 then udivW w (reg m .rax) (reg m r) else umodW w (reg m .rax) (reg m r)
  have hm : Match (Env.ofMachine m [] qr 0) (init []) m := match_ofMachine trivial trivial trivial trivial trivial
  have h := step_div hw (i := 0) (j := 1) (placed_infix hp hi) hm (by rw [show m.regs.get64 .rdx = 0 from hdx]; rcases hw with rfl | rfl <;> rfl) hne rfl rfl
  refine (eventually_reaches h).bind fun s ⟨⟨h1, h2⟩, hr'⟩ ↦ ?_
  have hk : ∀ r, calleeSaved r = true → (afterDiv 0 1 (init [])).reg r = some (.reg r) := by intro r; cases r <;> decide
  exact cont s h1 (h2.dmem_eq (Env.wf_nil _ _ _) rfl) h2.df (fun r hr ↦ h2.regs r _ (hk r hr)) (h2.regs .rsp (.reg .rsp) rfl) (h2.regs .rax (.var 0) rfl) (h2.regs .rdx (.var 1) rfl) (hr.trans hr')

set_option maxHeartbeats 800000 in
/-- **The buffer of the packs**: `G` groups of queries, `2 ^ h` packs of each. -/
theorem packs_room (hp : Placed recCode k) (hmem : PosixMemalignSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {G h : Nat} (hG : 0 < G) (hG' : G < 126) (hh : h < 16) (w456 : FrWord m0 456 (G * 8) st.data) (w440 : FrWord m0 440 h st.data)
    (hpc : st.pc = Host.addrOf (k + 5434)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' b, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' lines' ((b, 192 * (G * 2 ^ h)) :: own) packE st'.data → (b, 192 * (G * 2 ^ h)) ∉ own → b.toNat % 64 = 0 →
      st'.pc = Host.addrOf (k + 5890) → reg st'.data .rbp = b → reg st'.data .r15 = BitVec.ofNat 64 G → reg st'.data .r12 = BitVec.ofNat 64 (G * 2 ^ h) → FrWord m0 952 G st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have hrf : recFrame = 7816 := rfl
  have h2 := Nat.two_pow_pos h
  have h15 : 2 ^ h ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have hn0 : 0 < G * 2 ^ h := Nat.mul_pos hG h2
  have hn1 : G * 2 ^ h ≤ 125 * 2 ^ 15 := Nat.mul_le_mul (by omega) h15
  have e15 := shr_three G hG'
  have e12 : BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (G * 8)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 h) = BitVec.ofNat 64 (G * 2 ^ h) := by rw [e15, shl_nat _ (by omega)]
  generalize hN : G * 2 ^ h = N at *
  have ebx : BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (G * 8)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 h)) (BitVec.ofNat 64 6))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (G * 8)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 h)) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (192 * N) := by
    rw [e12, shl_nat _ (by decide), mulN, add_nat]
    exact congrArg _ (by omega)
  obtain ⟨hEg, hgw⟩ := got_region H hk (l := "posix_memalign") (by decide)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "posix_memalign", BitVec.ofNat 64 (G * 8), BitVec.ofNat 64 h]
  have hA : WideAt m0 recFrame [(gotAddr "posix_memalign", 8)] rA0 g := rfl
  refine seg_walk H hS hp hk vA0 hA hEg hpc (by seg_regs rA0) (by seg_words rA0 [List.nil_append] [word_nat w456, word_nat w440, hgw]) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · exact absurd (hl.2.1.1.symm.trans (no_above (x := N) (y := 48038396025285290) e12 rfl (by omega) (by decide))) (by decide)
  · have h0 := (and_same _).symm.trans ((is_eq hl.2.1.1).mpr rfl)
    have h0 : (BitVec.ofNat 64 (192 * N)).toNat = (BitVec.ofNat 64 0).toNat := congrArg BitVec.toNat (ebx.symm.trans h0)
    rw [nat64 (by omega), nat64 (by decide)] at h0
    omega
  obtain ⟨hM1, fw, rg, rp⟩ := seg_leaf (own1 := own) H hAr hS hk hA hEg (fun _ h ↦ h) hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8), (0, 960, 968), (0, 3144, 3152)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have f952 := fw (o := 952) (v := .bin .shr .W64 (.var 19) (.lit 3)) (by decide +kernel)
  rw [show ((Sym.bin .shr .W64 (.var 19) (.lit 3)).eval (rA0.envAt k g st.data)).toNat = G from (congrArg BitVec.toNat e15).trans (nat64 (by omega))] at f952
  refine ProverAsm.Whir.Open.memalign_step H hAr hmem hSr (by decide) (by decide) hM1.kept hl.2.2.1 (o := 3136) (al := 64) (by decide) (rp .rdi (o := 3136) rfl) (rg .rsi (v := .lit 64) rfl) ⟨by decide, 6, by decide, rfl⟩ (N := 192 * N)
    (by rw [show reg s1.data .rdx = BitVec.ofNat 64 (192 * N) from (hl.1.regs .rdx _ rfl).trans ebx, nat64 (by omega)]) (by omega) hr1 fun s2 σ2 hpc2 hsp2 hst her hr2 hx ↦ ?_
  obtain ⟨hsv, hf2, hs2, hq2⟩ := hst
  have hpc2' := hpc2.trans hl.2.2.2
  have sv : ∀ {r : Reg64} {v : Sym}, calleeSaved r = true → vA0.S2.reg r = some v → reg s2.data r = v.eval (rA0.envAt k g st.data) := fun h e ↦ (hsv _ h).trans (rg _ e)
  have a15 : reg s2.data .r15 = BitVec.ofNat 64 G := (sv (r := .r15) rfl (v := .bin .shr .W64 (.var 19) (.lit 3)) rfl).trans e15
  have a12 : reg s2.data .r12 = BitVec.ofNat 64 N := (sv (r := .r12) rfl (v := .bin .shl .W64 (.bin .shr .W64 (.var 19) (.lit 3)) (.var 20)) rfl).trans e12
  have f952' : FrWord m0 952 G s2.data := hf2.frWord f952 (by decide) (by decide)
  have hself : ∀ {σ3 : RtState} {own3 : List (BitVec 64 × Nat)}, CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ3 lines' own3 s2.data → FrWord m0 3136 (BitVec.ofNat 64 (wordOf s2.data.dmem (fr m0 3136) 8)).toNat s2.data := fun hk2 ↦
    word_self fun i hi ↦ by
      have hsl := slot_cases H hAr (F := recFrame) (by omega) (o := 3136 + i) (by omega)
      have := hk2.stk_map H (hsl.2.2 (by omega))
      rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hax : ∀ {v : BitVec 64} {b : Bool}, (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 v v) (BitVec.ofNat 64 0)) = b → b = !decide (v.setWidth 32 = 0) := fun h ↦ by
    rw [eax_zero] at h
    exact h.symm
  rcases hx with ⟨h0, hk2⟩ | ⟨h0, b, hw, hal, hnew, hk2⟩
  · -- The buffer was refused.
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, BitVec.ofNat 64 (wordOf s2.data.dmem (fr m0 3136) 8)]
    have hA2 : WideAt m0 recFrame [] rA1 g2 := rfl
    have w3136 := hself hk2
    have b18 : reg s2.data .rax = (Sym.var 18).eval (rA1.envAt k g2 s2.data) := rfl
    have r14 : reg s2.data .r14 = BitVec.ofNat 64 64 := sv rfl (v := .lit 64) rfl
    refine seg_walk H hS hp hk2 vA1 hA2 (extra_nil _) hpc2' (by seg_regs rA1) (by seg_words rA1 [List.nil_append] [w3136]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ (.refl s2) ⟨fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 _ ↦ ?_, fun s3 hl3 _ ↦ ?_, trivial⟩
    · obtain ⟨hM3, -⟩ := seg_leaf (own1 := own) H hAr hS hk2 hA2 (extra_nil _) (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
      refine refused_at (d := 64) H hS hp hM3.kept vAR ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun p hp' ↦ ?_) rfl hl3.2.2 hr3 fun st' h1 h2 ↦ stop _ (rec_lib (fails := fun v ↦ v.setWidth 32 ≠ 0) site_packs rfl hr1 hl.2.2.1 hl.2.2.2 her hpc2 hsp2 h0 h1 h2)
      simp only [rAR, List.mem_cons, List.not_mem_nil, or_false] at hp'
      exact hp'.imp_right fun h ↦ ⟨64, by rw [h], by rw [h]; exact (hl3.1.regs .r14 (.reg .r14) rfl).trans r14⟩
    all_goals
      have := hax hl3.2.1.2.1
      rw [show (Sym.var 18).eval (rA1.envAt k g2 s2.data) = reg s2.data .rax from rfl, decide_eq_false h0] at this
      cases this
  · -- The buffer is there.
    have hne := (hk2.la.2.2 _ (hk2.own.live _ List.mem_cons_self)).2.2.1
    have hM2 : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ2 lines' ((b, 192 * N) :: own) packE s2.data :=
      Mid.norm ⟨⟨hk2, hM1.frame.trans hf2, hM1.same.trans hs2, fun _ hb ↦ List.mem_cons_of_mem _ hb⟩, fun q hq ↦ (hq2 q hq).trans (hM1.state q hq)⟩ (by decide)
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, b]
    have hA2 : WideAt m0 recFrame [] rA1 g2 := rfl
    have b18 : reg s2.data .rax = (Sym.var 18).eval (rA1.envAt k g2 s2.data) := rfl
    refine seg_walk H hS hp hk2 vA1 hA2 (extra_nil _) hpc2' (by seg_regs rA1) (by seg_words rA1 [List.nil_append] [hw]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr2 ⟨fun s3 hl3 _ ↦ ?_, fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 _ ↦ ?_, trivial⟩
    · have := hax hl3.2.1.1
      rw [show (Sym.var 18).eval (rA1.envAt k g2 s2.data) = reg s2.data .rax from rfl, decide_eq_true h0] at this
      cases this
    · obtain ⟨hM3, -, rg3, -⟩ := seg_leaf H hAr hS hk2 hA2 (extra_nil _) hM2.sub hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
      exact cont s3 σ2 b ((hM2.trans_keep hM3).norm (by decide)) hnew hal hl3.2.2 (rg3 .rbp (v := .var 19) rfl) ((rg3 .r15 (v := .reg .r15) rfl).trans a15)
        ((rg3 .r12 (v := .reg .r12) rfl).trans a12) (hM3.word f952' (by decide) (by decide)) hr3
    · exact (hne (rax_is hl3.2.1.1)).elim

/-- The words of the environment that the code stores before the job. -/
structure PackEnv [Kraken.Labels] (m0 : MachineData) (b wp : BitVec 64) (q G n : Nat) (m : MachineData) : Prop where
  w640 : FrWord m0 640 (fr m0 3136).toNat m
  w3136 : FrWord m0 3136 wp.toNat m
  w3144 : FrWord m0 3144 q m
  w3152 : FrWord m0 3152 (fr m0 136).toNat m
  w3160 : FrWord m0 3160 (fr m0 600).toNat m
  w3168 : FrWord m0 3168 (fr m0 552).toNat m
  w1168 : FrWord m0 1168 b.toNat m
  w1176 : FrWord m0 1176 G m
  w1184 : FrWord m0 1184 n m

set_option maxHeartbeats 800000 in
/-- **The environment of the job and the number of its chunks.** -/
theorem packs_env (hp : Placed recCode k) (hS : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {G h q : Nat} {b wq : BitVec 64} (hG : 0 < G) (hG' : G < 126) (hh : h < 16) (w40 : FrWord m0 40 wq.toNat st.data)
    (w168 : FrWord m0 168 q st.data) (rbp : reg st.data .rbp = b) (r15 : reg st.data .r15 = BitVec.ofNat 64 G) (r12 : reg st.data .r12 = BitVec.ofNat 64 (G * 2 ^ h))
    (hpc : st.pc = Host.addrOf (k + 5890)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ' lines' own envL st'.data → PackEnv m0 b wq q G (G * 2 ^ h) st'.data →
      st'.pc = Host.addrOf (k + 5921) → reg st'.data .rbp = b → reg st'.data .r12 = BitVec.ofNat 64 (G * 2 ^ h) → reg st'.data .rax = BitVec.ofNat 64 (2 ^ h) → reg st'.data .rdx = BitVec.ofNat 64 0 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hrf : recFrame = 7816 := rfl
  have h2 := Nat.two_pow_pos h
  have h15 : 2 ^ h ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have hn1 : G * 2 ^ h ≤ 125 * 2 ^ 15 := Nat.mul_le_mul (by omega) h15
  have hz32 := hi_zero G hG' h hh
  have hdv : G * 2 ^ h / G = 2 ^ h := Nat.mul_div_cancel_left _ hG
  have hmd : G * 2 ^ h % G = 0 := Nat.mul_mod_right _ _
  generalize G * 2 ^ h = N at *
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [b, BitVec.ofNat 64 G, BitVec.ofNat 64 N, wq, BitVec.ofNat 64 q]
  have hA : WideAt m0 recFrame [] rA2 g := rfl
  refine seg_walk H hS hp hk vA2 hA (extra_nil _) hpc (by seg_regs rA2) (by seg_words rA2 [List.nil_append] [w40, word_nat w168]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun s1 hl _ ↦ ?_, fun s1 hl hr1 ↦ ?_, fun s1 hl _ ↦ ?_, trivial⟩
  · have h0 := (and_same _).symm.trans ((is_eq hl.2.1.1).mpr rfl)
    have h0 : (BitVec.ofNat 64 G).toNat = (BitVec.ofNat 64 0).toNat := congrArg BitVec.toNat h0
    rw [nat64 (by omega), nat64 (by decide)] at h0
    omega
  swap
  · exact absurd (hz32.symm.trans hl.2.1.1) (by decide)
  obtain ⟨hM1, fw, rg, -⟩ := seg_leaf (own1 := own) H hAr hS hk hA (extra_nil _) (fun _ h ↦ h) hl (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 648, 656), (0, 1176, 1200), (0, 3144, 3184)]) (by decide +kernel) fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
  have hM1 := hM1.norm (L' := envL) (by decide)
  have num : ∀ {o x : Nat} {j : Nat}, x < 2 ^ 64 → hasWord rA2 vA2.S1 0 (o + 8) (.var j) = true → (Sym.var j).eval (rA2.envAt k g st.data) = BitVec.ofNat 64 x → FrWord m0 o x s1.data := fun hx h e ↦ by
    have := fw h
    rwa [e, nat64 hx] at this
  have ptr : ∀ {o p : Nat}, hasWord rA2 vA2.S1 0 (o + 8) (.ptr 0 ((p + 8 : Nat) : Int)) = true → FrWord m0 o (fr m0 p).toNat s1.data := fun h ↦ by
    have := fw h
    rwa [wide_ptr hA] at this
  have hq64 : q < 2 ^ 64 := by rw [← w168.2]; exact wordOf_lt _ _
  have E1 : PackEnv m0 b wq q G N s1.data :=
    ⟨ptr (o := 640) (p := 3136) (by decide +kernel), fw (o := 3136) (v := .var 21) (by decide +kernel), num (o := 3144) (j := 22) hq64 (by decide +kernel) rfl, ptr (o := 3152) (p := 136) (by decide +kernel), ptr (o := 3160) (p := 600) (by decide +kernel),
      ptr (o := 3168) (p := 552) (by decide +kernel), fw (o := 1168) (v := .var 18) (by decide +kernel), num (o := 1176) (j := 19) (by omega) (by decide +kernel) rfl, num (o := 1184) (j := 20) (by omega) (by decide +kernel) rfl⟩
  have a15 : reg s1.data .r15 = BitVec.ofNat 64 G := rg .r15 (v := .var 19) rfl
  have aax : reg s1.data .rax = BitVec.ofNat 64 N := (rg .rax (v := .un .trunc .W32 (.var 20)) rfl).trans (trunc_small (x := N) (by omega))
  have lo32 : ∀ {x : Nat}, x < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 x)).toNat = x := fun hx ↦ by simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]; omega
  refine div_rest hp (.inl rfl) (r := .r15) (i := 5920) (by decide +kernel) hl.2.2 (rg .rdx (v := .lit 0) rfl) (fun h0 ↦ ?_) hr1 fun s2 p2 e1 e2 e3 e4 e5 e6 hr2 ↦ ?_
  · rw [a15] at h0
    have := congrArg BitVec.toNat h0
    rw [lo32 (by omega)] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp hG)
  have hM2 := hM1.still H (by omega) e1 e2 e4
  refine cont s2 hM2 ?_ p2 ((e3 .rbp rfl).trans (rg .rbp (v := .var 18) rfl)) ((e3 .r12 rfl).trans (rg .r12 (v := .var 20) rfl)) (e5.trans ?_) (e6.trans ?_) hr2
  · have up : ∀ {o x : Nat}, FrWord m0 o x s1.data → FrWord m0 o x s2.data := fun h ↦ by unfold FrWord; rw [e1]; exact h
    exact ⟨up E1.w640, up E1.w3136, up E1.w3144, up E1.w3152, up E1.w3160, up E1.w3168, up E1.w1168, up E1.w1176, up E1.w1184⟩
  · rw [aax, a15]
    unfold udivW
    rw [lo32 (by omega), lo32 (by omega), hdv]
  · rw [aax, a15]
    unfold umodW
    rw [lo32 (by omega), lo32 (by omega), hmd]

set_option maxHeartbeats 1600000 in
/-- **The packed weights**: `ws` the weights of the queries `qs`, `mu` variables; `hv` the high tensors. The buffer `b` of the packs is new. -/
theorem packs_made (hp : Placed recCode k) (hpg : Placed ProverX64V3Clmul.Whir.Closure0Closure0Closure02.code kg) (hmem : PosixMemalignSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hbud : rt.budget ≤ Sd + drainFrame) (hSd : 120 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hT0 : 0 < T)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {mu : Nat} {qs : List Nat} {ws : List E} (hwq : ws.length = qs.length) (hmu : mu < 31) (hq0 : 0 < qs.length) (hq : qs.length ≤ 1000)
    {wb : BitVec 64 × Nat} {hv : BitVec 64} (hwb : wb ∈ own) (hwn : 24 * qs.length ≤ wb.2) (hhb : (hv, 8 * highN mu qs.length) ∈ own) (hW : EsAt st.data.dmem wb.1 ws) (hH : KsAt st.data.dmem hv (highA mu qs).toList)
    (w8 : FrWord m0 8 (itAt tb).toNat st.data) (w40 : FrWord m0 40 wb.1.toNat st.data) (w136 : FrWord m0 136 (highN mu qs.length) st.data) (w144 : FrWord m0 144 hv.toNat st.data) (w152 : FrWord m0 152 (highN mu qs.length) st.data)
    (w168 : FrWord m0 168 qs.length st.data) (w440 : FrWord m0 440 (mu - mu / 2) st.data) (w456 : FrWord m0 456 (padOf qs.length) st.data) (w552 : FrWord m0 552 (mu / 2) st.data) (w600 : FrWord m0 600 mu st.data)
    (hpc : st.pc = Host.addrOf (k + 5434)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' l2 b, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' l2 ((b, 192 * (packA mu qs ws).size) :: own) packL st'.data →
      st'.pc = Host.addrOf (k + 6059) → reg st'.data .rbp = b → reg st'.data .r12 = BitVec.ofNat 64 (packA mu qs ws).size → FrWord m0 952 ((qs.length + 7) / 8) st'.data → PacksAt st'.data.dmem b (packA mu qs ws) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have hh : mu - mu / 2 < 16 := by omega
  have h2 := Nat.two_pow_pos (mu - mu / 2)
  have h15 : 2 ^ (mu - mu / 2) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have hG : 0 < (qs.length + 7) / 8 := by omega
  rw [pack_size] at cont
  have Ro := siteRo_of hE hI vts_mem.1
  have hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb) := fun hx ↦ Ro.off H (.inl (.inr (.inl hx)))
  refine packs_room hp hmem hSr hE hI htb hk hG (by omega) hh w456 w440 hpc hr stop fun s1 σ1 b hM1 hnew hal hpc1 rbp1 r151 r121 f952 hr1 ↦ ?_
  have u1 : ∀ {o x : Nat}, clear packE o = true → o + 8 ≤ frN → FrWord m0 o x st.data → FrWord m0 o x s1.data := fun h h' hw ↦ hM1.word hw h h'
  refine packs_env hp hS8 hE hI htb hM1.kept hG (by omega) hh (u1 (by decide) (by decide) w40) (u1 (by decide) (by decide) w168) rbp1 r151 r121 hpc1 hr1 fun s2 hM2 E2 hpc2 rbp2 r122 rax2 rdx2 hr2 ↦ ?_
  have hM12 := (hM1.trans hM2).norm (L' := packE) (by decide)
  have u2 : ∀ {o x : Nat}, clear packE o = true → o + 8 ≤ frN → FrWord m0 o x st.data → FrWord m0 o x s2.data := fun h h' hw ↦ hM12.word hw h h'
  have f952' : FrWord m0 952 ((qs.length + 7) / 8) s2.data := hM2.word f952 (by decide) (by decide)
  let x : Nat → BitVec 64 := fun j ↦ if j = 18 then BitVec.ofNat 64 (2 ^ (mu - mu / 2)) else BitVec.ofNat 64 0
  refine task_walk H hAr hS8 (A := rA3) (ws := []) vA3 rfl rfl rfl ⟨rfl, rfl, rfl⟩ hto hp hM2.kept (x := x) (fun perf eff p hp' ↦ ?_) (fun _ _ w hw ↦ absurd hw List.not_mem_nil) (u2 (by decide) (by decide) w8) hpc2 hr2 (fun lf hlf ↦ ?_)
    fun perf eff hT hA ↦ ?_
  · simp only [rA3, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rax2
    · exact .inr rdx2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hT56 : T < 2 ^ 56 := hE.few.2.2
  have hbk : (b, 192 * ((qs.length + 7) / 8 * 2 ^ (mu - mu / 2))) ∈ (b, 192 * ((qs.length + 7) / 8 * 2 ^ (mu - mu / 2))) :: own := List.mem_cons_self
  have hes : ∀ {c : BitVec 64 × Nat}, c ∈ own → ∀ {n}, n ≤ c.2 → ∀ q, InRange c.1 n q → s2.data.dmem.get? q = st.data.dmem.get? q := fun hc _ hn q hq ↦ hM12.same _ hc q (Nat.lt_of_lt_of_le hq hn)
  have hW2 : EsAt s2.data.dmem wb.1 ws := ProverX64V3Clmul.Whir.Chunks.es_agree (hes hwb (by rw [hwq]; exact hwn)) hW
  have hH2 : KsAt s2.data.dmem hv (highA mu qs).toList := ProverX64V3Clmul.Whir.ChunkWalk.ks_agree (hes hhb (by rw [Array.length_toList, high_size (by omega)])) hH
  -- From a leaf on.
  have key : ∀ {lf : Leaf} {s3 : MachineState}, lf.Holds (rA3.envAt k (gT m0 tb perf eff x) s2.data) k s3 → lf.S.reg .rsp = some (.ptr 0 ((0 + 8 : Nat) : Int)) → writesWithin lf.S [(0, 384, 400), (0, 616, 624), (2, 0, 1)] = true →
      hasWord rA3 lf.S 0 616 (.ptr 0 384) = true → hasWord rA3 lf.S 0 384 (.ptr 0 648) = true → hasWord rA3 lf.S 0 392 (.ptr 0 1176) = true →
      lf.S.reg .r14 = some (.bin .sub .W64 (.bin .sub .W64 (.un .trunc .W32 (.var 18)) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 19) (.lit 1)) (.lit 1) (.lit 0))) → lf.S.reg .r12 = some (.reg .r12) → lf.S.reg .rbp = some (.reg .rbp) →
      (s3.pc = Host.addrOf (k + 5946) ∧ 2 ≤ T ∨ s3.pc = Host.addrOf (k + 6049)) → Reaches s0 s3 → Eventually (step1 Host.exe) R s3 := by
    intro lf s3 hl q1 q2 q3 q4 q5 q6 q7 q8 hpc3 hr3
    obtain ⟨hL, hf, -, hptr⟩ := task_leaf H hAr hS8 hA hM2.kept hl q1 q2 (by decide)
    have r14 : reg s3.data .r14 = BitVec.ofNat 64 (2 ^ (mu - mu / 2)) := (hl.1.regs .r14 _ q6).trans (count_word _ hh)
    have body : ∀ {m : MachineData} {F' : Nat}, F' ≤ S → recFrame ≤ F' → Lead m0 F' tb s2.data m → FrSame m0 recFrame frN [] s3.data.dmem m.dmem →
        ProverAsm.Whir.Open.ChunkBody site60 m0 recFrame ((b, 192 * ((qs.length + 7) / 8 * 2 ^ (mu - mu / 2))) :: own) packedRo (inducePackedJob (packedAt m0 b wb.1 hv) ws (highA mu qs) mu (mu / 2)) m ∧
          tasks (inducePackedJob (packedAt m0 b wb.1 hv) ws (highA mu qs) mu (mu / 2)) = 2 ^ (mu - mu / 2) := fun {m F'} hF hFF hLm hfm ↦ by
      have v3 : ∀ {o x : Nat}, o + 8 ≤ frN → FrWord m0 o x s3.data → FrWord m0 o x m := fun h' hw ↦ hfm.frWord hw rfl h'
      have v2 : ∀ {o x : Nat}, clear [(376, 392), (608, 616)] o = true → o + 8 ≤ frN → FrWord m0 o x s2.data → FrWord m0 o x m := fun h h' hw ↦ v3 h' (hf.frWord hw h h')
      refine packed_body hE hI htb hM2.kept hLm hF hFF (bb := (b, 192 * ((qs.length + 7) / 8 * 2 ^ (mu - mu / 2)))) (wb := wb) (hb := (hv, 8 * highN mu qs.length)) ?_ hbk (List.mem_cons_of_mem _ hwb) (List.mem_cons_of_mem _ hhb)
        (fun h ↦ hnew (h ▸ hwb)) (fun h ↦ hnew (h ▸ hhb)) (by rw [hwq]) (by rw [hwq]; exact hwn) (by rw [high_size (by omega)]) (by show b.toNat % 16 = 0; omega) hW2 hH2 (by omega) (by omega) hmu (by rw [high_size (by omega), hwq]; rfl)
      simp only [packedPtrs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hwq]
      exact ⟨v3 (by decide) (hptr (o := 608) (p := 376) q3), v3 (by decide) (hptr (o := 376) (p := 640) q4), v3 (by decide) (hptr (o := 384) (p := 1168) q5), v2 (by decide) (by decide) E2.w1168, v2 (by decide) (by decide) E2.w1176, v2 (by decide) (by decide) E2.w1184,
        v2 (by decide) (by decide) E2.w640, v2 (by decide) (by decide) E2.w3136, v2 (by decide) (by decide) E2.w3144, v2 (by decide) (by decide) E2.w3152, v2 (by decide) (by decide) E2.w3160, v2 (by decide) (by decide) E2.w3168,
        v2 (by decide) (by decide) (u2 (by decide) (by decide) w136), v2 (by decide) (by decide) (u2 (by decide) (by decide) w144), v2 (by decide) (by decide) (u2 (by decide) (by decide) w152), v2 (by decide) (by decide) (u2 (by decide) (by decide) w600),
        v2 (by decide) (by decide) (u2 (by decide) (by decide) w552)⟩
    have ht := (body (by omega) (Nat.le_refl _) hL fun _ _ _ ↦ rfl).2
    refine job_done H hAr hp site60_ok rfl (by decide) (by decide) rfl Ro ((ro_of hE hI).sub packedRo_sub) hd hbud hS hT0 hM2.kept hL hf (u2 (by decide) (by decide) w8) (by decide) (fun h1 h2 h3 h4 ↦ (body h1 h2 h3 h4).1)
      (inducePacked_run kg hpg rt Sd T _ cell _ _ _ _ _ _ hSd) (inducePacked_alone hpg hSd ?_ ?_) (A := rA4) (r := .r14) (kr := [.r12, .rbp]) (by rw [ht]; exact r14) rfl hpc3 vA4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun lf' hlf' ↦ ?_)
      (B := rX 6056) vXa rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide +kernel) (fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact ⟨by simp [site60], rfl, rfl⟩) (own2 := own) (fun _ h ↦ List.mem_cons_of_mem _ h) (fun c hc q hq ho ↦ ?_) hr3 fun s4 σ4 l4 d hM4 hpc4 hreg4 hnw hr4 ↦ ?_
    · show 0 < (ws.length + 7) / 8 * 2 ^ (mu - mu / 2)
      rw [hwq]; exact Nat.mul_pos hG h2
    · show 0 < (ws.length + 7) / 8
      rw [hwq]; exact hG
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf'
      rcases hlf' with rfl | rfl
      · refine .inl ⟨_, rfl, fun {env st'} he hh ↦ ?_⟩
        have h0 := (and_same _).symm.trans ((is_eq hh.2.1.1).mpr rfl)
        have h0 : (env.vars 20).toNat = (BitVec.ofNat 64 0).toNat := congrArg BitVec.toNat h0
        rw [he, ht, nat64 (by omega), nat64 (by decide)] at h0
        omega
      · exact .inr ⟨_, _, rfl, by decide +kernel⟩
    · have ho : InRange b (192 * ((ws.length + 7) / 8 * 2 ^ (mu - mu / 2))) q := ho
      rw [hwq] at ho
      exact hnew (live_eq hM2.kept.la (hM2.kept.own.live _ hbk) (hM2.kept.own.live _ (List.mem_cons_of_mem _ hc)) ho hq ▸ hc)
    · have hMz := (((hM12.trans_keep (hM4.less fun _ h ↦ h)).norm (L' := packL) (by decide)))
      refine cont s4 σ4 l4 b hMz hpc4 ((hreg4 .rbp (by simp)).trans ((hl.1.regs .rbp _ q8).trans rbp2)) ((hreg4 .r12 (by simp)).trans ((hl.1.regs .r12 _ q7).trans r122)) (hM4.word f952' (by decide) (by decide)) (packs_of ?_ fun j hj i hi ↦ ?_) hr4
      · rw [pack_size]
        exact (hM4.kept.la.2.2 _ (hM4.kept.own.live _ hbk)).2.1
      · have e : packA mu qs ws = ProverAsm.Model.Whir.Induce.packWeights ws (highA mu qs) (mu - mu / 2) ((ws.length + 7) / 8) := by rw [packA, hwq]
        have hj' : j < (inducePackedJob (packedAt m0 b wb.1 hv) ws (highA mu qs) mu (mu / 2)).n := by
          show j < (ws.length + 7) / 8 * 2 ^ (mu - mu / 2)
          rw [hwq, ← pack_size (ws := ws)]; exact hj
        rw [e]
        exact (hnw j hj' i hi).trans (congrArg some (inducePacked_new _ _ _ _ _ _ hj' i))
  have hsum : ∀ {c : Bool}, (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1)) = c → c = false → 2 ≤ T := fun h hc ↦ by
    subst hc
    rw [Bool.or_eq_false_iff, add_nat, ult_nat (by omega) (by decide), eq_nat (by omega) (by decide), decide_eq_false_iff_not, decide_eq_false_iff_not] at h
    omega
  exact ⟨fun s3 hl hr3 ↦ key hl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (.inr hl.2.2) hr3,
    fun s3 hl hr3 ↦ key hl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (.inr hl.2.2) hr3,
    fun s3 hl hr3 ↦ key hl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (.inl ⟨hl.2.2, hsum hl.2.1.1 rfl⟩) hr3, trivial⟩

end

#guard_axioms packs_room
#guard_axioms packs_env
#guard_axioms packs_made

end

end ProverAsm.Whir.Rec.Weights
