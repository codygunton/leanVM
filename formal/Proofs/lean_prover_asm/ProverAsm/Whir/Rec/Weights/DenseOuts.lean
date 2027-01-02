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
open ProverAsm.Model.Whir.Induce (evalSkAtVks size_queryTableA)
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
  refine alloc_mid halloc H hAr hSr site_outs (Mid.start hM1.kept) hl.2.2.1 hl.2.2.2 hr1 (n := 24 * 2 ^ mu) (by omega) (by rw [adi, nat64 (by omega)]) (rg .rsi (v := .lit 8) rfl) (fun s2 σ2 hM2 hpc2 h0 hR hsv2 hr2 hstop ↦ ?_)
    fun s2 σ2 hM2 hpc2 h0 h8 hno2 hsv2 hr2 ↦ ?_
  all_goals
    let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, BitVec.ofNat 64 mu, BitVec.ofNat 64 (mu / 2)]
    have hA2 : WideAt m0 recFrame [] rB1 g2 := rfl
    have b18 : reg s2.data .rax = (Sym.var 18).eval (rB1.envAt k g2 s2.data) := rfl
    have b15 := (hsv2 .r15 rfl).trans a15
    have b552 : FrWord m0 552 (mu / 2) s2.data := hM2.word f552 (by decide) (by decide)
    refine seg_walk H hS hp hM2.kept vB1 hA2 (extra_nil _) hpc2 (by seg_regs rB1) (by seg_words rB1 [List.nil_append] [word_nat b552]) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ (.refl s2) ⟨fun s3 hl3 hr3 ↦ ?_, fun s3 hl3 hr3 ↦ ?_, trivial⟩
  · -- The buffer was refused.
    obtain ⟨hM3, -⟩ := seg_leaf (own1 := own) H hAr hS hM2.kept hA2 (extra_nil _) (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    refine refused_at (d := 8) H hS hp hM3.kept vBR ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun p hp' ↦ ?_) rfl hl3.2.2 hr3 (by assumption) fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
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
  have hM13 := ((hM1.trans hM2).trans_keep hM3).norm (L' := outsE) (by decide)
  exact cont s3 σ2 _ hM13 hno2 hl3.2.2 ((rg3 .rbx rfl).trans e0) (rg3 .r12 (v := .var 18) rfl)
    ⟨ptr (o := 640) (p := 608) (by decide +kernel), ptr (o := 608) (p := 744) (by decide +kernel), ptr (o := 616) (p := 1168) (by decide +kernel), fw3 (o := 1168) (v := .var 18) (by decide +kernel), num (o := 1176) (by omega) (by decide +kernel) e2,
      num (o := 1184) (by omega) (by decide +kernel) e1, ptr (o := 744) (p := 3136) (by decide +kernel), ptr (o := 3136) (p := 256) (by decide +kernel), ptr (o := 3144) (p := 456) (by decide +kernel), ptr (o := 3152) (p := 960) (by decide +kernel),
      ptr (o := 3160) (p := 952) (by decide +kernel), num (o := 848) (by omega) (by decide +kernel) e1, hM3.word (hM2.word f960 (by decide) (by decide)) (by decide) (by decide), hM3.word (hM2.word f968 (by decide) (by decide)) (by decide) (by decide),
      hM3.word (hM2.word f976 (by decide) (by decide)) (by decide) (by decide)⟩ (hr2.trans hr3)

set_option maxHeartbeats 1600000 in
/-- **The outputs are the table of the queries** `qs` with the weights `ws`: `lv` the low tensors, `b` the packs. The buffer `c` of the outputs is new. -/
theorem outs_made (hp : Placed recCode k) (hpg : Placed ProverX64V3Clmul.Whir.Closure1Closure0Closure02.code kg) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hbud : rt.budget ≤ Sd + drainFrame) (hSd : 72 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hT0 : 0 < T)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) {mu : Nat} {qs : List Nat} {ws : List E} (hwq : ws.length = qs.length) (hmu : mu < 31) (hq0 : 0 < qs.length) (hq : qs.length ≤ 1000)
    {lv b : BitVec 64} (hlb : (lv, 8 * lowN mu qs.length) ∈ own) (hpb : (b, 192 * (packA mu qs ws).size) ∈ own) (hL : KsAt st.data.dmem lv (lowA mu qs).toList) (hP : PacksAt st.data.dmem b (packA mu qs ws))
    (w8 : FrWord m0 8 (itAt tb).toNat st.data) (w256 : FrWord m0 256 (lowN mu qs.length) st.data) (w264 : FrWord m0 264 lv.toNat st.data) (w272 : FrWord m0 272 (lowN mu qs.length) st.data)
    (w456 : FrWord m0 456 (padOf qs.length) st.data) (w552 : FrWord m0 552 (mu / 2) st.data) (w600 : FrWord m0 600 mu st.data) (w952 : FrWord m0 952 ((qs.length + 7) / 8) st.data)
    (r12 : reg st.data .r12 = BitVec.ofNat 64 (packA mu qs ws).size) (rbp : reg st.data .rbp = b)
    (hpc : st.pc = Host.addrOf (k + 6059)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' l2 c, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' l2 ((c, 24 * 2 ^ mu) :: own) outsL st'.data →
      st'.pc = Host.addrOf (k + 6229) → reg st'.data .r12 = c → FrWord m0 848 (2 ^ mu) st'.data → FrWord m0 960 (packA mu qs ws).size st'.data → FrWord m0 968 b.toNat st'.data →
      EsAt st'.data.dmem c (queryTableA mu qs ws).toList → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have h2 := Nat.two_pow_pos (mu - mu / 2)
  have h2m := Nat.two_pow_pos mu
  have h15 : 2 ^ (mu - mu / 2) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have h30 : 2 ^ mu ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have hG : 0 < (qs.length + 7) / 8 := by omega
  have hsz := pack_size (mu := mu) (qs := qs) (ws := ws)
  have hsz64 : (packA mu qs ws).size < 2 ^ 64 := by
    have := (hk.la.2.2 _ (hk.own.live _ hpb)).2.2.2.2.2
    dsimp only at this
    omega
  have Ro := siteRo_of hE hI vts_mem.2
  have hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb) := fun hx ↦ Ro.off H (.inl (.inr (.inl hx)))
  refine outs_room hp halloc hSr hE hI htb hk hmu hsz64 w600 w552 r12 rbp hpc hr stop fun s2 σ1 c hM12 hnew hpc2 rbx2 r122 E2 hr2 ↦ ?_
  have u2 : ∀ {o x : Nat}, clear outsE o = true → o + 8 ≤ frN → FrWord m0 o x st.data → FrWord m0 o x s2.data := fun h h' hw ↦ hM12.word hw h h'
  let x : Nat → BitVec 64 := fun j ↦ if j = 18 then BitVec.ofNat 64 (mu / 2) else BitVec.ofNat 64 (2 ^ mu)
  refine task_walk H hAr hS8 (A := rB2) (ws := [fw 848 (.var 19)]) vB2 rfl rfl rfl ⟨rfl, rfl, rfl⟩ hto hp hM12.kept (x := x) (fun perf eff p hp' ↦ ?_) (fun _ _ w hw ↦ ?_) (u2 (by decide) (by decide) w8) hpc2 hr2 (fun lf hlf ↦ ?_)
    fun perf eff hT hA ↦ ?_
  · simp only [rB2, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr rbx2
  · obtain rfl := List.mem_singleton.mp hw
    exact ⟨rfl, rfl, by decide, word_nat E2.w848⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hT56 : T < 2 ^ 56 := hE.few.2.2
  have hbk : (c, 24 * 2 ^ mu) ∈ (c, 24 * 2 ^ mu) :: own := List.mem_cons_self
  have hes : ∀ {d : BitVec 64 × Nat}, d ∈ own → ∀ q, InRange d.1 d.2 q → s2.data.dmem.get? q = st.data.dmem.get? q := fun hc q hq ↦ hM12.same _ hc q hq
  have hL2 : KsAt s2.data.dmem lv (lowA mu qs).toList := ProverX64V3Clmul.Whir.ChunkWalk.ks_agree (fun q hq ↦ hes hlb q (by rwa [Array.length_toList, low_size (by omega)] at hq)) hL
  have hP2 : PacksAt s2.data.dmem b (packA mu qs ws) := ProverX64V3Clmul.Whir.InduceBasis.packs_agree (hes hpb) hP
  -- From a leaf on.
  have key : ∀ {lf : Leaf} {s3 : MachineState}, lf.Holds (rB2.envAt k (gT m0 tb perf eff x) s2.data) k s3 → lf.S.reg .rsp = some (.ptr 0 ((0 + 8 : Nat) : Int)) → writesWithin lf.S [(2, 0, 1)] = true →
      lf.S.reg .rbx = some (.bin .add .W64 (.bin .shr .W64 (.bin .sub .W64 (.var 19) (.lit 1)) (.var 18)) (.lit 1)) → lf.S.reg .r12 = some (.reg .r12) →
      (s3.pc = Host.addrOf (k + 6118) ∧ 2 ≤ T ∨ s3.pc = Host.addrOf (k + 6221)) → Reaches s0 s3 → Eventually (step1 Host.exe) R s3 := by
    intro lf s3 hl q1 q2 q6 q7 hpc3 hr3
    obtain ⟨hL', hf, -, -⟩ := task_leaf H hAr hS8 hA hM12.kept hl q1 q2 (by decide)
    have rbx : reg s3.data .rbx = BitVec.ofNat 64 (2 ^ (mu - mu / 2)) := (hl.1.regs .rbx _ q6).trans (outs_word _ hmu)
    have body : ∀ {m : MachineData} {F' : Nat}, F' ≤ S → recFrame ≤ F' → Lead m0 F' tb s2.data m → FrSame m0 recFrame frN [] s3.data.dmem m.dmem →
        ProverAsm.Whir.Open.ChunkBody site61 m0 recFrame ((c, 24 * 2 ^ mu) :: own) basisRo (induceBasisJob (basisAt m0 c lv b) (packA mu qs ws) (lowA mu qs) ((qs.length + 7) / 8) mu (mu / 2)) m ∧
          tasks (induceBasisJob (basisAt m0 c lv b) (packA mu qs ws) (lowA mu qs) ((qs.length + 7) / 8) mu (mu / 2)) = 2 ^ (mu - mu / 2) := fun {m F'} hF hFF hLm hfm ↦ by
      have v2 : ∀ {o x : Nat}, o + 8 ≤ frN → FrWord m0 o x s2.data → FrWord m0 o x m := fun h' hw ↦ hfm.frWord (hf.frWord hw rfl h') rfl h'
      have v1 : ∀ {o x : Nat}, clear outsE o = true → o + 8 ≤ frN → FrWord m0 o x st.data → FrWord m0 o x m := fun h h' hw ↦ v2 h' (u2 h h' hw)
      refine basis_body hE hI htb hM12.kept hLm hF hFF (bb := (c, 24 * 2 ^ mu)) (lb := (lv, 8 * lowN mu qs.length)) (pb := (b, 192 * (packA mu qs ws).size)) ?_ hbk (List.mem_cons_of_mem _ hlb) (List.mem_cons_of_mem _ hpb)
        (fun h ↦ hnew (h ▸ hlb)) (fun h ↦ hnew (h ▸ hpb)) rfl (by rw [low_size (by omega)]) rfl hL2 hP2 hG hmu (low_size (by omega)) hsz
      simp only [basisPtrs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [hsz] at E2
      exact ⟨v2 (by decide) E2.w640, v2 (by decide) E2.w608, v2 (by decide) E2.w616, v2 (by decide) E2.w1168, v2 (by decide) E2.w1176, v2 (by decide) E2.w1184, v2 (by decide) E2.w744, v2 (by decide) E2.w3136, v2 (by decide) E2.w3144,
        v2 (by decide) E2.w3152, v2 (by decide) E2.w3160, v1 (by decide) (by decide) w256, v1 (by decide) (by decide) w264, v1 (by decide) (by decide) w272, v1 (by decide) (by decide) w456, v2 (by decide) E2.w960, v2 (by decide) E2.w968,
        v2 (by decide) E2.w976, v1 (by decide) (by decide) w952⟩
    have ht := (body (by omega) (Nat.le_refl _) hL' fun _ _ _ ↦ rfl).2
    refine job_done H hAr hp site61_ok rfl (by decide) (by decide) rfl Ro ((ro_of hE hI).sub basisRo_sub) hd hbud hS hT0 hM12.kept hL' hf (u2 (by decide) (by decide) w8) (by decide) (fun h1 h2 h3 h4 ↦ (body h1 h2 h3 h4).1)
      (induceBasis_run kg hpg rt Sd T _ cell _ _ _ _ _ _ _ hSd) (induceBasis_alone hpg hSd h2m (Nat.two_pow_pos _)) (A := rB3) (r := .rbx) (kr := [.r12]) rfl (by rw [ht]; exact rbx) rfl hpc3 vB3 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun lf' hlf' ↦ ?_)
      (B := rX 6226) vXb rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide +kernel) (fun r hr ↦ by
        obtain rfl := List.mem_singleton.mp hr
        exact ⟨by simp [site61], rfl, rfl⟩) (own2 := own) (fun _ h ↦ List.mem_cons_of_mem _ h) (fun d hc q hq ho ↦ ?_) hr3 fun s4 σ4 l4 d hM4 hpc4 hreg4 hnw hr4 ↦ ?_
    · obtain rfl := List.mem_singleton.mp hlf'
      exact .inr ⟨_, _, rfl, by decide +kernel⟩
    · have ho : InRange c (24 * 2 ^ mu) q := ho
      exact hnew (live_eq hM12.kept.la (hM12.kept.own.live _ hbk) (hM12.kept.own.live _ (List.mem_cons_of_mem _ hc)) ho hq ▸ hc)
    · refine cont s4 σ4 l4 c ((hM12.trans_keep hM4).norm (by decide)) hpc4 ((hreg4 .r12 (by simp)).trans ((hl.1.regs .r12 _ q7).trans r122)) (hM4.word E2.w848 (by decide) (by decide)) (hM4.word E2.w960 (by decide) (by decide))
        (hM4.word E2.w968 (by decide) (by decide)) ?_ hr4
      rw [← induced_eq (by omega) hwq]
      have hl' : (ProverAsm.Model.Whir.Induce.induceBasis mu (evalSkAtVks mu) qs ws).toList.length = 2 ^ mu := by rw [Array.length_toList, induced_eq (by omega) hwq, size_queryTableA]
      refine es_of (by rw [hl']; exact (hM4.kept.la.2.2 _ (hM4.kept.own.live _ hbk)).2.1) fun j hj i hi ↦ ?_
      rw [hl'] at hj
      rw [ProverAsm.Model.Whir.Induce.array_getD_toList (ProverAsm.Model.Whir.Induce.induceBasis mu (evalSkAtVks mu) qs ws) j 0]
      exact (hnw j hj i hi).trans (congrArg some (induceBasis_new (basisAt m0 c lv b) mu (evalSkAtVks mu) qs ws d hj i))
  have hsum : ∀ {c : Bool}, CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 2) = c → c = false → 2 ≤ T := fun h hc ↦ by
    subst hc
    rw [add_nat, ult_nat (by omega) (by decide), decide_eq_false_iff_not] at h
    omega
  exact ⟨fun s3 hl hr3 ↦ key hl rfl (by decide +kernel) rfl rfl (.inr hl.2.2) hr3, fun s3 hl hr3 ↦ key hl rfl (by decide +kernel) rfl rfl (.inr hl.2.2) hr3,
    fun s3 hl hr3 ↦ key hl rfl (by decide +kernel) rfl rfl (.inl ⟨hl.2.2, hsum hl.2.1.1 rfl⟩) hr3, trivial⟩

end

#guard_axioms outs_room
#guard_axioms outs_made

end

end ProverAsm.Whir.Rec.Weights
