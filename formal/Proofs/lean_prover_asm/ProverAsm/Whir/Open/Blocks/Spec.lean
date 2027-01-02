module

public import ProverAsm.Whir.Open.Blocks.Walks
public import ProverAsm.Whir.Open.Blocks.Job
public import ProverAsm.Whir.Open.Calls.Body
public import ProverAsm.Whir.Open.Calls.Quiet
public import ProverAsm.Whir.Open.Calls.Malloc
import all ProverAsm.Whir.Open.Blocks.Walks
import all ProverAsm.Whir.Open.Checks.Spec
import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The tags of the stack's equal blocks (x86-64)

`blocks_open`: from directive 2271 (`AtRings`) the run comes to directive 2532 (`AtEmpty`), where the terms are empty but for the tags of the stack's blocks, or to a refused allocation. The pool runs the
job (`pool_tags`), or the code itself does (`loop_all`).
-/

namespace ProverAsm.Whir.Open.Blocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open.Checks
open ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverX64V3Clmul.Whir.EqualBlocks (blocks bit equalBlocksLabel)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that this stretch writes. -/
def LB : List (Nat × Nat) := [(24, 40), (56, 64), (64, 68), (88, 104), (120, 128), (264, 272), (368, 400), (416, 440), (640, 664), (5248, 5384), (10280, 10304), (11864, 11888)]

/-- The blocks of the stack. -/
abbrev nb (a : OpenArgs) : Nat := blocks a.stack.toArray

/-- **The body between 2271 and 2532**: what the cut keeps, and what has stayed since the state `m1`, whose held blocks are `own1`. The words `ws` are in the frame. -/
structure St [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (own1 : List (BitVec 64 × Nat))
    (m1 : MachineData) (f : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (ws : List (Nat × Nat)) (m : MachineData) : Prop where
  body : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m
  same : Same m0 a.ps LB own1 m1.dmem m.dmem
  words : ∀ w ∈ ws, OfrWord m0 w.1 w.2 m

/-- The ghosts of `atA`. -/
def valsA [Kraken.Labels] (a : OpenArgs) : List (BitVec 64) := [gotAddr "malloc", a.stackVec, a.stackBuf, BitVec.ofNat 64 a.stack.length, BitVec.ofNat 64 a.rest.length, BitVec.ofNat 64 a.μ]

/-- The words from 2316 on. -/
def wordsB (a : OpenArgs) : List (Nat × Nat) :=
  [(96, 10), (120, a.μ - 6), (368, a.stackBuf.toNat), (376, nb a), (640, 0), (648, 8), (656, 0), (10280, 0), (10288, 8), (10296, 0)]

/-- The words from 2340 on: with the chain of pointers and the tags' buffer `p`. -/
def wordsC (a : OpenArgs) (m0 : MachineData) (p : BitVec 64) : List (Nat × Nat) :=
  [(32, p.toNat), (432, p.toNat), (384, (ofr m0 432).toNat), (392, (ofr m0 368).toNat), (264, (ofr m0 384).toNat)] ++ wordsB a

/-- The words from 2356 on: with the address of `IN_TASK` and the number of blocks. -/
def wordsD [Kraken.Labels] (a : OpenArgs) (m0 : MachineData) (tb p : BitVec 64) : List (Nat × Nat) := [(56, (itAt tb).toNat), (24, nb a)] ++ wordsC a m0 p

end

public section

section
variable [Host] {rt : Runtime} {S Sr Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m1 : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own own1 : List (BitVec 64 × Nat)} {f : Nat} {s0 st : MachineState} {q p : BitVec 64} {ws : List (Nat × Nat)} {calls : List LibSite}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-! ## The sizes -/

/-- **The stack**: whole lanes of at least `2 ^ 10` words, in a block that the call took. -/
theorem stack_facts (hE : OpenPre rt S σ T pool wp tb cell sc a m0) : 16 ≤ a.μ ∧ a.μ ≤ 30 ∧ 1024 ≤ a.stack.length ∧ a.stack.length ≤ 2 ^ 30 ∧ 2 ^ (a.μ - 6) ∣ a.stack.length ∧
    ∃ cap, (a.stackBuf, 8 * cap) ∈ a.owned ∧ a.stack.length ≤ cap ∧ KsAt m0.dmem a.stackBuf a.stack ∧ WordAt m0.dmem (off a.stackVec 8) 8 a.stackBuf.toNat ∧ WordAt m0.dmem (off a.stackVec 16) 8 a.stack.length ∧
      Mapped m0.dmem a.stackVec 24 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hlad, -, ⟨hv, hks⟩, hl, h1, h64, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htk, -⟩ := hE
  obtain ⟨b1, b2⟩ := ladder_mu hlad
  have hm : Mapped m0.dmem a.stackVec 24 := mapped_words (n := 3) fun j hj ↦ vec_mapped hv hj
  obtain ⟨cap, hc, h8, h16, hle, -⟩ := hv
  have h10 : 2 ^ 10 ≤ 2 ^ (a.μ - 6) := Nat.pow_le_pow_right (by decide) (by omega)
  have h24 : 2 ^ (a.μ - 6) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlo : 2 ^ (a.μ - 6) ≤ a.stack.length := by rw [hl]; exact Nat.le_mul_of_pos_left _ h1
  have hhi : a.stack.length ≤ 64 * 2 ^ 24 := by rw [hl]; exact Nat.mul_le_mul h64 h24
  have hw : wordOf m0.dmem a.stackVec 8 = cap := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
  refine ⟨b1, b2, by omega, by omega, ⟨_, hl.trans (Nat.mul_comm _ _)⟩, cap, htk _ (List.mem_filter.mpr ⟨List.mem_append_left _ (by rw [hw]; exact List.mem_cons_self), decide_eq_true (by show 0 < 8 * cap; omega)⟩),
    hle, hks, ProverAsm.Bus.X64.wordAt_of_usizeAt h8, ProverAsm.Bus.X64.wordAt_of_usizeAt h16, hm⟩

omit [Host] in
theorem sub_num {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 64) : BinOp.sub.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x - y) := by
  show ext .W64 (low .W64 _ - low .W64 _) = _
  rw [ext64, low64, low64]
  apply BitVec.eq_of_toNat_eq
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [nat64 hx, nat64 (by omega)]; exact h), nat64 hx, nat64 (by omega), nat64 (by omega)]

omit [Host] in
theorem shr_ten {x : Nat} (hx : x < 2 ^ 64) : BinOp.shr.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (x / 1024) := by
  show ext .W64 (low .W64 (BitVec.ofNat 64 x) >>> shiftCount .W64 (BitVec.ofNat 64 10)) = _
  rw [ext64, low64, show shiftCount .W64 (BitVec.ofNat 64 10) = 10 from by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, nat64 hx, nat64 (by omega), Nat.shiftRight_eq_div_pow]

/-! ## The state from one point to the next -/

theorem St.step (h : St rt S σ T pool wp tb cell sc a m0 own1 m1 f σ' lines own ws m) {f' : Nat} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {own' : List (BitVec 64 × Nat)} {m' : MachineData} {L : List (Nat × Nat)}
    (hb : Body rt S σ T pool wp tb cell sc a m0 f' σ2 l2 own' m') (hs : Same m0 a.ps L own1 m.dmem m'.dmem)
    (hL : ((LB ++ L).all fun r ↦ Nat.ble r.2 r.1 || LB.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true)
    (hc : ws.all (fun w ↦ clear L w.1 && Nat.ble (w.1 + 8) (openFrame + 24)) = true) : St rt S σ T pool wp tb cell sc a m0 own1 m1 f' σ2 l2 own' ws m' :=
  ⟨hb, (h.same.trans hs fun _ h ↦ h).weaken (fun _ h ↦ h) hL, hs.words hc h.words⟩

theorem St.more {ws' : List (Nat × Nat)} (h : St rt S σ T pool wp tb cell sc a m0 own1 m1 f σ' lines own ws m) (hw : ∀ w ∈ ws', OfrWord m0 w.1 w.2 m) :
    St rt S σ T pool wp tb cell sc a m0 own1 m1 f σ' lines own (ws' ++ ws) m := ⟨h.body, h.same, fun w hm ↦ (List.mem_append.mp hm).elim (hw w) (h.words w)⟩

omit [Host] in
/-- Word `o` of the frame, as a template asks it. -/
theorem fr_ask {d : DataMem} {o : Nat} {x : BitVec 64} (h : WordAt d (ofr m0 o) 8 x.toNat) : WordAt d ((frameReg m0 openFrame 16).1 + BitVec.ofNat 64 (o + 8)) 8 x.toNat := fr_word h

omit [Host] in
theorem ofr_ptr (o : Nat) : (frameReg m0 openFrame 16).1 + BitVec.ofInt 64 (((o + 8 : Nat) : Int)) = ofr m0 o := by
  rw [BitVec.ofInt_natCast]
  exact frame_slot o

/-! ## From 2271 to the call of `__tls_get_addr` -/

/-- **Directive 2316**: `malloc` returned `p`. -/
structure AtMal (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (own1 : List (BitVec 64 × Nat)) (m1 : MachineData)
    (σ' : RtState) (own : List (BitVec 64 × Nat)) (p : BitVec 64) (m : MachineData) : Prop where
  st : St rt S σ T pool wp tb cell sc a m0 own1 m1 openFrame σ' sc.lines own (wordsB a) m
  rax : reg m .rax = p
  rbp : reg m .rbp = BitVec.ofNat 64 (nb a)
  r14 : reg m .r14 = BitVec.ofNat 64 a.stack.length

/-- **From 2316**: a null answer ends the process; else `__tls_get_addr` is called. -/
theorem from_malloc (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hsub : ∀ b ∈ own1, b ∈ own) (h : AtMal rt S σ T pool wp tb cell sc a m0 own1 m1 σ' own p st.data)
    (hpc : st.pc = Host.addrOf (k + 2316)) (hit : st.data.dmem.get? (itAt tb) = some 0) : Eventually (step1 Host.exe) (fun e ↦ (p = 0 ∧ e.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg e.data .rdi ≠ 0) ∨
      (p ≠ 0 ∧ e.pc = Kraken.label! "__tls_get_addr@PLT" ∧ retOf e.data = Host.addrOf (k + 2340) ∧ reg e.data .rdi = addrOf inTaskTlsIndexLabel ∧ reg e.data .rbp = BitVec.ofNat 64 (nb a) ∧
        reg e.data .r14 = BitVec.ofNat 64 a.stack.length ∧ St rt S σ T pool wp tb cell sc a m0 own1 m1 (openFrame + 8) σ' sc.lines own (wordsC a m0 p) e.data ∧
        e.data.dmem.get? (itAt tb) = some 0)) st := by
  have hrs : atB.regions (ghosts m0 openFrame [p, BitVec.ofNat 64 (nb a), reg st.data .rbx, BitVec.ofNat 64 a.stack.length]) = frameReg m0 openFrame 16 :: [] := rfl
  have hz : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0))).eval (atB.envAt k (ghosts m0 openFrame [p, BitVec.ofNat 64 (nb a), reg st.data .rbx, BitVec.ofNat 64 a.stack.length]) st.data) = b →
      b = !decide (p = 0) := fun h ↦ by
    rw [← h]
    show (!(CmpOp.eq.apply .W64 (BinOp.and.apply .W64 p p) 0)) = _
    rw [show BinOp.and.apply .W64 p p = p from by show ext .W64 (low .W64 _ &&& low .W64 _) = _; rw [ext64, low64, BitVec.and_self]]
    congr 1
  refine open_walk (s0 := st) E h.st.body [] (fun _ hb ↦ (nomatch hb)) wB rfl rfl hrs (fun _ hr ↦ (nomatch hr)) .nil hpc (fun r hr ↦ ?_) (fun _ hw ↦ (nomatch hw)) (fun _ hp ↦ (nomatch hp)) (fun _ hp ↦ (nomatch hp))
    ⟨rfl, trivial, trivial⟩ (.refl _) ⟨fun e hl _ hk ↦ ?_, fun e hl her hk ↦ ?_, trivial⟩
  · simp only [atB, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact h.st.body.kept.rsp.trans (body_rsp openFrame)
    · exact h.rax
    · exact h.rbp
    · rfl
    · exact h.r14
  · have h0 : p ≠ 0 := by have := hz hl.2.1.1; simpa using this
    obtain ⟨hb, hs, hq⟩ := hk (o := 0) (f' := openFrame + 8) [(0, 0, 8), (0, 40, 48), (0, 272, 280), (0, 392, 408), (0, 440, 448)] (by decide +kernel) (by omega) (by decide +kernel) fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
    have word : ∀ (o : Nat) (v : Sym) {x : BitVec 64}, hasWord atB wB.S0 0 (o + 8) v = true → v.eval (atB.envAt k (ghosts m0 openFrame [p, BitVec.ofNat 64 (nb a), reg st.data .rbx, BitVec.ofNat 64 a.stack.length]) st.data) = x →
        OfrWord m0 o x.toNat e.data := fun o v x h hx ↦ by
      have := tmpl_word (st := st) hrs hl h
      rwa [hx] at this
    have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, wB.S0.reg r = some v → v.eval (atB.envAt k (ghosts m0 openFrame [p, BitVec.ofNat 64 (nb a), reg st.data .rbx, BitVec.ofNat 64 a.stack.length]) st.data) = x → reg e.data r = x :=
      fun _ _ _ h hx ↦ (tmpl_reg (st := st) hl h).trans hx
    refine .done _ (.inr ⟨h0, hl.2.2.1, hl.2.2.2, rg .rdi (.label inTaskTlsIndexLabel) (by decide +kernel) rfl, rg .rbp (.var 19) (by decide +kernel) rfl, rg .r14 (.var 21) (by decide +kernel) rfl, ?_, (hq _ E.home.taskOff.1 fun p hp h0 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact absurd rfl h0).trans hit⟩)
    refine (h.st.step hb (hs.weaken (L' := frOf [(0, 0, 8), (0, 40, 48), (0, 272, 280), (0, 392, 408), (0, 440, 448)]) (fun b hb ↦ List.mem_filter.mpr ⟨hsub b hb, decide_eq_true List.not_mem_nil⟩) (by decide +kernel))
      (by decide +kernel) rfl).more fun w hw ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact word 32 (.var 18) (by decide +kernel) rfl
    · exact word 432 (.var 18) (by decide +kernel) rfl
    · exact word 384 (.ptr 0 440) (by decide +kernel) (ofr_ptr 432)
    · exact word 392 (.ptr 0 376) (by decide +kernel) (ofr_ptr 368)
    · exact word 264 (.ptr 0 392) (by decide +kernel) (ofr_ptr 384)
  · have h0 : p = 0 := by have := hz hl.2.1.1; simpa using this
    obtain ⟨hb, -, -⟩ := hk (o := 8) (f' := openFrame) [] (by decide +kernel) (by omega) (by decide +kernel) fun _ hp ↦ (nomatch hp)
    refine open_walk (s0 := e) (g := ghosts m0 openFrame [reg e.data .rbp]) E hb [] (fun _ hb ↦ (nomatch hb)) wF rfl rfl rfl (fun _ hr ↦ (nomatch hr)) .nil hl.2.2 (fun r hr ↦ ?_) (fun _ hw ↦ (nomatch hw)) (fun _ hp ↦ (nomatch hp))
      (fun _ hp ↦ (nomatch hp)) ⟨rfl, trivial⟩ (.refl _) ⟨fun z hz _ _ ↦ .done _ (.inl ⟨h0, hz.2.2.1, ?_⟩), trivial⟩
    · simp only [atF, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hb.kept.rsp.trans (body_rsp openFrame)
      · rfl
    · rw [(tmpl_reg (st := e) hz (r := .rdi) (v := .lit 1) (by decide +kernel) : reg z.data .rdi = _)]
      show BitVec.ofNat 64 1 ≠ 0
      decide

/-- **From 2271 to 2316**, and on to the call of `__tls_get_addr`, or to the refused allocation. -/
theorem to_tls (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) {e pt pw : BitVec 64 × Nat} {ct cw : Nat}
    (h : AtRings rt S σ T pool wp tb cell sc a m0 σ' own1 st.data e pt pw ct cw) (hpc : st.pc = Host.addrOf (k + 2271)) (hr0 : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun e ↦ StageStop (openStage k calls) s0 e ∨ ∃ p σ2, (p, nb a) ∉ own1 ∧ p ≠ 0 ∧
      e.pc = Kraken.label! "__tls_get_addr@PLT" ∧ retOf e.data = Host.addrOf (k + 2340) ∧ reg e.data .rdi = addrOf inTaskTlsIndexLabel ∧ reg e.data .rbp = BitVec.ofNat 64 (nb a) ∧
        reg e.data .r14 = BitVec.ofNat 64 a.stack.length ∧ St rt S σ T pool wp tb cell sc a m0 own1 st.data (openFrame + 8) σ2 sc.lines ((p, nb a) :: own1) (wordsC a m0 p) e.data ∧
        e.data.dmem.get? (itAt tb) = some 0) st := by
  have H := E.home
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, l1, l2, hdvd, cap, ho, hcap, hks, v8, v16, vm⟩ := stack_facts E.pre
  have hB := kept_clr H (by omega) h.mid.kept
  have hnb : nb a = a.stack.length / 1024 := rfl
  have hsvr : (a.stackVec, 24) ∈ a.regions.tail := by simp [OpenArgs.regions]
  have hrs : atA.regions (ghosts m0 openFrame (valsA a)) = frameReg m0 openFrame 16 :: [(gotAddr "malloc", 8), (a.stackVec, 24)] := rfl
  have hms : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E hB hms
  have hwv : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt m0.dmem (off a.stackVec o) 8 v → WordAt st.data.dmem (off a.stackVec o) 8 v := fun {o v} ho hw ↦ hw.of_agree fun i hi ↦
    clr_keep E hB hsvr (hw.1 i hi) (by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by omega))
  have hn32 : a.rest.length < 2 ^ 64 := by
    have : OfrWord m0 18064 a.rest.length st.data := h.mid.words (18064, a.rest.length) (by simp [openLate])
    exact this.2 ▸ wordOf_lt_pow _ _ 8
  have e6 : BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (a.μ - 6) := sub_num (by omega) (by omega)
  have c1 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (a.μ - 6)) (BitVec.ofNat 64 6) = false := by rw [ult_lit (by omega) (by decide)]; exact decide_eq_false (by omega)
  have c2 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (a.μ - 6)) (BitVec.ofNat 64 10) = false := by rw [ult_lit (by omega) (by decide)]; exact decide_eq_false (by omega)
  have e10 := shr_ten (x := a.stack.length) (by omega)
  refine open_walk (s0 := s0) E hB [] (fun _ hb ↦ (nomatch hb)) wA rfl rfl hrs (fun r hr ↦ ?_) ?_ hpc (fun r hr ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun _ hp ↦ (nomatch hp))
    ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩ hr0 ⟨fun e hl _ _ ↦ ?_, fun e hl _ _ ↦ ?_, fun e hl _ _ ↦ ?_, fun e hl _ _ ↦ ?_, fun e hl _ _ ↦ ?_, fun e hl hre hk ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hgot.1
    · exact clr_arg E hB hsvr (Nat.zero_lt_succ _) vm
  · exact List.pairwise_pair.mpr (arg_got E.pre hB.kept hsvr (Nat.zero_lt_succ _) hms)
  · simp only [atA, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hB.kept.rsp.trans (body_rsp openFrame)
    · exact h.count
  · simp only [atA, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hw
    have lw : ∀ {o v : Nat}, (o, v) ∈ openLate a → OfrWord m0 o v st.data := fun {o v} h' ↦ h.mid.words (o, v) h'
    have mw : ∀ {o v : Nat}, (o, v) ∈ (168, a.rest.length) :: midWords a pw → OfrWord m0 o v st.data := fun {o v} h' ↦ h.mid.more (o, v) h'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show WordAt _ (gotAddr "malloc" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hgot.2
    · exact hwv (by decide) v8
    · show WordAt _ (off a.stackVec 16) 8 (BitVec.ofNat 64 a.stack.length).toNat
      rw [nat64 (by omega)]
      exact hwv (by decide) v16
    · refine fr_ask (x := a.stackVec + BitVec.ofInt 64 0) ?_
      rw [ptr0]
      exact lw (by simp [openLate])
    · exact word_in (n := 16) (lw (o := 18064) (v := a.rest.length) (by simp [openLate])) (nat64 hn32)
    · exact word_in (n := 16) (mw (o := 168) (v := a.rest.length) (by simp)) (nat64 hn32)
    · exact word_in (n := 16) (x := BitVec.ofNat 64 1) (lw (o := 216) (v := 1) (by simp [openLate])) rfl
    · exact word_in (n := 16) (lw (o := 72) (v := a.μ) (by simp [openLate])) (nat64 (by omega))
    · exact word_in (n := 16) (x := BitVec.ofNat 64 6) (mw (o := 192) (v := 6) (by simp [midWords])) rfl
  · rw [List.mem_singleton.mp hp]
    rfl
  · -- The powers that are left are as many as the other claims.
    exfalso
    have hz : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 a.rest.length)) = true := hl.2.1.1
    rw [eq_lit hn32 hn32, decide_eq_true rfl] at hz
    exact absurd hz (by decide)
  · -- A lane has at least 6 variables.
    exfalso
    have hz : CmpOp.ult.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 6) = true := hl.2.1.1
    rw [e6, c1] at hz
    exact absurd hz (by decide)
  · -- The stack has whole lanes.
    exfalso
    have hz : (!CmpOp.eq.apply .W64 (BinOp.bzhi.apply .W64 (BitVec.ofNat 64 a.stack.length) (BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6)))
      (BitVec.ofNat 64 63))) (BitVec.ofNat 64 0)) = true := hl.2.1.1
    have ht : UnOp.trunc.apply .W32 (BitVec.ofNat 64 (a.μ - 6)) = BitVec.ofNat 64 (a.μ - 6) := by
      show ((BitVec.ofNat 64 (a.μ - 6)).setWidth 32).setWidth 64 = _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, nat64 (by omega)]
      omega
    rw [e6, ht, (count_lit ⟨a.μ - 6, by omega⟩).1, bzhi_lit (by omega) (by omega) hdvd, eq_lit (by decide) (by decide)] at hz
    exact absurd hz (by decide)
  · -- A lane has at least 10 variables.
    exfalso
    have hz : CmpOp.ult.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 10) = true := hl.2.1.1
    rw [e6, c2] at hz
    exact absurd hz (by decide)
  · -- The stack has a block.
    exfalso
    have hz : CmpOp.eq.apply .W64 (BinOp.shr.apply .W64 (BitVec.ofNat 64 a.stack.length) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [e10, eq_lit (by omega) (by decide), decide_eq_true_iff] at hz
    omega
  · obtain ⟨hb, hs, hq⟩ := hk (o := 0) (f' := openFrame + 8) [(0, 0, 8), (0, 104, 112), (0, 128, 136), (0, 376, 392), (0, 424, 440), (0, 648, 672), (0, 5256, 5264), (0, 5288, 5296), (0, 10288, 10312)] (by decide +kernel)
      (by omega) (by decide +kernel) fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
    have word : ∀ (o : Nat) (v : Sym) {x : BitVec 64} {n : Nat}, hasWord atA wA.S5 0 (o + 8) v = true → v.eval (atA.envAt k (ghosts m0 openFrame (valsA a)) st.data) = x → x.toNat = n → OfrWord m0 o n e.data := fun o v x n h hx hn ↦ by
      have := tmpl_word (st := st) hrs hl h
      rwa [hx, hn] at this
    have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, wA.S5.reg r = some v → v.eval (atA.envAt k (ghosts m0 openFrame (valsA a)) st.data) = x → reg e.data r = x := fun _ _ _ h hx ↦ (tmpl_reg (st := st) hl h).trans hx
    have hit : e.data.dmem.get? (itAt tb) = some 0 := (hq _ H.taskOff.1 fun p hp h0 ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd rfl h0).trans (task_zero h.mid.kept.inTask)
    have hk1 := kept_of_clr H (by omega) hb hit
    have hdi : (reg e.data .rdi).toNat = nb a := by
      rw [rg .rdi (.bin .shr .W64 (.var 21) (.lit 10)) (by decide +kernel) e10, nat64 (by omega), hnb]
    have hSame : Same m0 a.ps LB own1 st.data.dmem e.data.dmem := hs.weaken (fun b hb ↦ List.mem_filter.mpr ⟨hb, decide_eq_true List.not_mem_nil⟩) (by decide +kernel)
    have hW : ∀ w ∈ wordsB a, OfrWord m0 w.1 w.2 e.data := fun w hw ↦ by
      simp only [wordsB, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine word 96 (.ite (.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.lit 6)) (.lit 10)) (.bin .sub .W64 (.var 23) (.lit 6)) (.lit 10)) (x := BitVec.ofNat 64 10) (by decide +kernel) ?_ rfl
        show (if CmpOp.ult.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 10) then BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 6) else BitVec.ofNat 64 10) = _
        rw [e6, c2]
        rfl
      · exact word 120 (.bin .sub .W64 (.var 23) (.lit 6)) (by decide +kernel) e6 (nat64 (by omega))
      · exact word 368 (.var 20) (by decide +kernel) rfl rfl
      · exact word 376 (.bin .shr .W64 (.var 21) (.lit 10)) (by decide +kernel) e10 (nat64 (by omega))
      · exact word 640 (.lit 0) (by decide +kernel) rfl rfl
      · exact word 648 (.lit 8) (by decide +kernel) rfl rfl
      · exact word 656 (.lit 0) (by decide +kernel) rfl rfl
      · exact word 10280 (.lit 0) (by decide +kernel) rfl rfl
      · exact word 10288 (.lit 8) (by decide +kernel) rfl rfl
      · exact word 10296 (.lit 0) (by decide +kernel) rfl rfl
    have rbp : reg e.data .rbp = BitVec.ofNat 64 (nb a) := rg .rbp (.bin .shr .W64 (.var 21) (.lit 10)) (by decide +kernel) e10
    have r14 : reg e.data .r14 = BitVec.ofNat 64 a.stack.length := rg .r14 (.var 21) (by decide +kernel) rfl
    have S1 : St rt S σ T pool wp tb cell sc a m0 own1 st.data (openFrame + 8) σ' sc.lines own1 (wordsB a) e.data := ⟨hb, hSame, hW⟩
    refine malloc_step H E.args hmal hSr (by decide) (by decide) hk1 hl.2.2.1 hdi (by omega) hre fun r σ2 hpc2 hsp2 hstay her hr2 hx ↦ ?_
    have hsame2 : Same m0 a.ps [] own1 e.data.dmem r.data.dmem := ⟨hstay.2.1, hstay.2.2.1, hstay.2.2.2⟩
    rcases hx with ⟨h0, why, hk2⟩ | ⟨h0, -, hnew, hk2⟩
    · have hM : AtMal rt S σ T pool wp tb cell sc a m0 own1 st.data σ2 own1 0 r.data := ⟨S1.step (kept_clr H (by omega) hk2) hsame2 (by decide +kernel) rfl, h0, (hstay.1 .rbp rfl).trans rbp, (hstay.1 .r14 rfl).trans r14⟩
      refine (eventually_reaches (from_malloc E (fun _ h ↦ h) hM (hpc2.trans hl.2.2.2) (task_zero hk2.inTask))).mono fun z ⟨hz, hrz⟩ ↦ ?_
      rcases hz with ⟨-, hz⟩ | ⟨hz, -⟩
      · exact .inl (malloc_refused (by decide +kernel) hre hl.2.2.1 hl.2.2.2 her hpc2 hsp2 h0 hrz ⟨hz.1, hz.2, why⟩)
      · exact absurd rfl hz
    · have hM : AtMal rt S σ T pool wp tb cell sc a m0 own1 st.data σ2 ((reg r.data .rax, nb a) :: own1) (reg r.data .rax) r.data :=
        ⟨S1.step (kept_clr H (by omega) hk2) hsame2 (by decide +kernel) rfl, rfl, (hstay.1 .rbp rfl).trans rbp, (hstay.1 .r14 rfl).trans r14⟩
      refine (from_malloc E (fun _ h ↦ List.mem_cons_of_mem _ h) hM (hpc2.trans hl.2.2.2) (task_zero hk2.inTask)).mono fun z hz ↦ ?_
      rcases hz with ⟨hz, -⟩ | ⟨-, hz⟩
      · exact absurd hz h0
      · exact .inr ⟨_, σ2, hnew, h0, hz⟩

/-! ## `IN_TASK` and the number of threads -/

/-- **From 2340**: `IN_TASK` is set, and the job goes to the pool, which then has at least two threads, or the code runs it. -/
theorem from_tls (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : St rt S σ T pool wp tb cell sc a m0 own1 m1 openFrame σ' lines own (wordsC a m0 p) st.data) (hsub : ∀ b ∈ own1, b ∈ own)
    (h0 : st.data.dmem.get? (itAt tb) = some 0) (hpc : st.pc = Host.addrOf (k + 2340)) (rax : reg st.data .rax = tb) (rbp : reg st.data .rbp = BitVec.ofNat 64 (nb a))
    (r14 : reg st.data .r14 = BitVec.ofNat 64 a.stack.length) :
    Eventually (step1 Host.exe) (fun e ↦ (e.pc = Host.addrOf (k + 2466) ∨ (e.pc = Host.addrOf (k + 2356) ∧ 2 ≤ T)) ∧ reg e.data .rbp = BitVec.ofNat 64 (nb a) ∧
      St rt S σ T pool wp tb cell sc a m0 own1 m1 openFrame σ' lines own (wordsD a m0 tb p) e.data) st := by
  have H := E.home
  have hA := E.args
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, l1, l2, -⟩ := stack_facts E.pre
  have hk0 := kept_of_clr H (by omega) h.body h0
  have hnb : nb a = a.stack.length / 1024 := rfl
  obtain ⟨perf, eff, t1, t2, t3, t4, -⟩ : TopologyAt T st.data.dmem := hk0.ready.1.1
  have htm : ∀ {q}, InRange (addrOf topologyLabel) topoBytes q → PoolByte σ T pool wp cell sc m0 q := fun hq ↦ .inl (.inr (.inl hq))
  have hseen : Seen S m0 16 st.data.dmem (addrOf topologyLabel, 20) := by
    refine ⟨Nat.zero_lt_succ _, H.wraps.1, fun i hi ↦ ?_, fun q hq ↦ (H.poolByte (htm hq)).1, fun i hi hq ↦ (hA.still i hi).2.1 (htm hq)⟩
    have hi : i < 20 := hi
    by_cases h8 : i < 8
    · exact t1.1 i h8
    · by_cases h16 : i < 16
      · have := t2.1 (i - 8) (by omega)
        rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
      · have := t3.1 (i - 16) (by omega)
        rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this
  have hitop : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb) := fun hq ↦ E.img.inTaskOff (.inl (.inr (.inl hq)))
  have hap : Apart (itAt tb) 1 (addrOf topologyLabel) 20 := Fragment.apart_of_disjoint (by decide) (by decide) (clr_task E h.body).noWrap hseen.noWrap fun q hq hq' ↦ hitop (one_eq hq ▸ hq')
  have hTb : perf + eff < 2 ^ 64 ∨ 2 ≤ T := by omega
  have hpl : (BitVec.ofNat 64 perf).toNat = perf := nat64 (t1.2 ▸ wordOf_lt_pow _ _ 8)
  have hel : (BitVec.ofNat 64 eff).toNat = eff := nat64 (t2.2 ▸ wordOf_lt_pow _ _ 8)
  let g := ghosts m0 openFrame [tb, BitVec.ofNat 64 (nb a), BitVec.ofNat 64 a.stack.length, itAt tb, addrOf topologyLabel, BitVec.ofNat 64 perf, BitVec.ofNat 64 eff]
  have hrs : atC.regions g = frameReg m0 openFrame 16 :: [(itAt tb, 1), (addrOf topologyLabel, 20)] := rfl
  have fin : ∀ {lf : Leaf} {e : MachineState}, lf.S = wC.S0 ∨ lf.S = wC.S1 → lf.Holds (atC.envAt k g st.data) k e →
      (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = openFrame + 8 → writesWithin lf.S lim = true → LimOk atC g tb [] lim →
        Body rt S σ T pool wp tb cell sc a m0 f' σ' lines own e.data ∧ Same m0 a.ps (frOf lim) (own.filter (· ∉ ([] : List (BitVec 64 × Nat)))) st.data.dmem e.data.dmem ∧
          ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (atC.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → e.data.dmem.get? q = st.data.dmem.get? q) →
      reg e.data .rbp = BitVec.ofNat 64 (nb a) ∧ St rt S σ T pool wp tb cell sc a m0 own1 m1 openFrame σ' lines own (wordsD a m0 tb p) e.data := fun {lf e} hlf hl hk ↦ by
    have hck : ∀ {P : SState → Prop}, P wC.S0 → P wC.S1 → P lf.S := fun h0 h1 ↦ hlf.elim (fun h ↦ h ▸ h0) fun h ↦ h ▸ h1
    obtain ⟨hb, hs, -⟩ := hk (o := 8) (f' := openFrame) [(0, 32, 40), (0, 64, 72), (1, 0, 1)] (hck (P := fun s ↦ s.reg .rsp = _) (by decide +kernel) (by decide +kernel)) (by omega)
      (hck (P := fun s ↦ writesWithin s _ = true) (by decide +kernel) (by decide +kernel)) fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact .inl ⟨rfl, by decide⟩
        · exact .inl ⟨rfl, by decide⟩
        · exact .inr ⟨by decide, fun b n hb ↦ by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (itAt tb, 1) = some (b, n) from hb))
            exact ⟨Nat.le_refl _, .inl ⟨rfl, rfl⟩⟩⟩
    have word : ∀ (o : Nat) (v : Sym) {x : BitVec 64}, hasWord atC lf.S 0 (o + 8) v = true → v.eval (atC.envAt k g st.data) = x → OfrWord m0 o x.toNat e.data := fun o v x h hx ↦ by
      have := tmpl_word (st := st) hrs hl h
      rwa [hx] at this
    refine ⟨(tmpl_reg (st := st) hl (r := .rbp) (v := .var 19) (hck (P := fun s ↦ s.reg .rbp = _) (by decide +kernel) (by decide +kernel))).trans rfl,
      (h.step hb (hs.weaken (L' := [(24, 32), (56, 64)]) (fun b hb ↦ List.mem_filter.mpr ⟨hsub b hb, decide_eq_true List.not_mem_nil⟩) (by decide +kernel)) (by decide +kernel) rfl).more fun w hw ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact word 56 itS (hck (P := fun s ↦ hasWord atC s 0 _ _ = true) (by decide +kernel) (by decide +kernel)) rfl
    · have := word 24 (.var 19) (x := BitVec.ofNat 64 (nb a)) (hck (P := fun s ↦ hasWord atC s 0 _ _ = true) (by decide +kernel) (by decide +kernel)) rfl
      rwa [nat64 (by omega)] at this
  refine open_walk (s0 := st) (g := g) E h.body [] (fun _ hb ↦ (nomatch hb)) wC rfl rfl hrs (fun r hr ↦ ?_) (List.pairwise_pair.mpr hap) hpc (fun r hr ↦ ?_) (fun w hw ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    ⟨trivial, trivial, trivial, trivial⟩ (.refl _) ⟨fun e hl _ hk ↦ ?_, fun e hl _ hk ↦ ?_, fun e hl _ hk ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact clr_task E h.body
    · exact hseen
  · simp only [atC, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h.body.kept.rsp.trans (body_rsp openFrame)
    · exact rax
    · exact rbp
    · exact r14
  · simp only [atC, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · show WordAt _ (itAt tb + BitVec.ofNat 64 0) 1 0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hk0.inTask
    · show WordAt _ (addrOf topologyLabel + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 perf).toNat
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hpl]
      exact t1
    · show WordAt _ (addrOf topologyLabel + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 eff).toNat
      rw [hel]
      exact t2
    · exact t3
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact (ptr0 _).symm
  · exact .done _ ⟨.inl hl.2.2, fin (.inl rfl) hl hk⟩
  · exact .done _ ⟨.inl hl.2.2, fin (.inr rfl) hl hk⟩
  · refine .done _ ⟨.inr ⟨hl.2.2, ?_⟩, fin (.inr rfl) hl hk⟩
    rcases hTb with hlt | hT
    · have hz : (CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1) ||
        CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1)) = false := hl.2.1.1
      rw [add_lit, ult_lit (by omega) (by decide), eq_lit (by omega) (by decide)] at hz
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hz
      omega
    · exact hT

/-! ## The tags -/

/-- The tags of the blocks from `0` to `n` are written in the buffer `p`. -/
abbrev Tags (a : OpenArgs) (p : BitVec 64) (n : Nat) (d : DataMem) : Prop := ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = some (bit a.stack.toArray i)

/-- **Directive 2499**: all tags are there. -/
structure AtFin (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (own1 : List (BitVec 64 × Nat)) (m1 : MachineData)
    (own : List (BitVec 64 × Nat)) (p : BitVec 64) (m : MachineData) : Prop where
  st : ∃ σ2 l2, St rt S σ T pool wp tb cell sc a m0 own1 m1 openFrame σ2 l2 own (wordsD a m0 tb p) m
  tags : Tags a p (nb a) m.dmem

/-- **The chain of pointers**, from the words and the stack's bytes. -/
theorem chain_of (hw : ∀ w ∈ wordsD a m0 tb p, OfrWord m0 w.1 w.2 m) (hks : KsAt m.dmem a.stackBuf a.stack) : Chain m0 a.stackBuf p a.stack.toArray m.dmem :=
  ⟨hw (264, (ofr m0 384).toNat) (by simp [wordsD, wordsC]), hw (384, (ofr m0 432).toNat) (by simp [wordsD, wordsC]), hw (392, (ofr m0 368).toNat) (by simp [wordsD, wordsC]),
    hw (432, p.toNat) (by simp [wordsD, wordsC]), hw (368, a.stackBuf.toNat) (by simp [wordsD, wordsC, wordsB]), hw (376, nb a) (by simp [wordsD, wordsC, wordsB]), hks⟩

/-- **The pool runs the job.** -/
theorem pool_tags {ke : Nat} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hke : Placed ProverX64V3Clmul.Whir.EqualBlocksClosure0Closure0.code ke) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hbud : ProverX64V3Clmul.Whir.EqualBlocks.frame + rt.budget ≤ Sd) (hSd : Sd + drainFrame + 8 + openFrame ≤ S) (hT : 2 ≤ T) {cap : Nat} (ho : (a.stackBuf, 8 * cap) ∈ own1) (hcap : a.stack.length ≤ cap)
    (hnew : (p, nb a) ∉ own1) (h : St rt S σ T pool wp tb cell sc a m0 own1 m1 openFrame σ' lines ((p, nb a) :: own1) (wordsD a m0 tb p) st.data) (hks : KsAt st.data.dmem a.stackBuf a.stack)
    (rbp : reg st.data .rbp = BitVec.ofNat 64 (nb a)) (hpc : st.pc = Host.addrOf (k + 2356)) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf (k + 2499) ∧ AtFin rt S σ T pool wp tb cell sc a m0 own1 m1 ((p, nb a) :: own1) p e.data) st := by
  have H := E.home
  have hF : openFrame = 18056 := rfl
  have hdr : drainFrame = 128 := rfl
  have hfr : ProverX64V3Clmul.Whir.EqualBlocks.frame = 64 := rfl
  have hS := E.stack
  obtain ⟨-, -, l1, l2, -⟩ := stack_facts E.pre
  have hnb : nb a = a.stack.length / 1024 := rfl
  have hgp : NoWrap (addrOf globalPanicCountLabel) 8 := E.pre.2.2.2.2.1.1.1.1
  have L : Lead m0 openFrame tb (Clr tb st.data) st.data := ⟨rfl, h.body.kept.df, fun q hq ↦ by
    by_cases hx : q = itAt tb
    · rw [hx]; exact h.body.map
    · rwa [clr_ne hx] at hq, fun q hq ↦ (clr_ne fun hx ↦ hq (.inr hx)).symm⟩
  have hmem : ∀ b ∈ own1, b ∈ (p, nb a) :: own1 := fun _ h ↦ List.mem_cons_of_mem _ h
  have hp1 := own_live h.body.kept (b := (p, nb a)) List.mem_cons_self
  have hJ : BodyJob site rt T cell m0 openFrame Sd ((p, nb a) :: own1) _ _ _ _ _ _ _ st.data := body_job (ke := ke) H h.body.kept hke (by omega) E.img.inTaskGot hbud L (chain_of h.words hks) (by rw [rbp, nat64 (by omega)])
    (hmem _ ho) (by show 8 * a.stack.toArray.size ≤ 8 * cap; rw [List.size_toArray]; omega) List.mem_cons_self fun e ↦ hnew (e ▸ ho)
  refine (disp_step H h.body.kept E.args site_ok E.placed (siteRo E.pre E.img hgp) L (by decide) (by decide) (by omega) hT (by decide) (by decide) (fun _ hx ↦ (nomatch hx)) (by omega) hd hJ hpc).mono
    fun e ⟨hpc', _, D⟩ ↦ ?_
  obtain ⟨σ2, l2, hkept⟩ := D.kept
  have hout : ∀ {b q}, b ∈ own1 → InRange b.1 b.2 q → ¬ (blocksAt m0 a.stackBuf p).Out a.stack.toArray q := fun {b q} hb hq hx ↦
    hnew (own_eq h.body.kept (hmem b hb) List.mem_cons_self hq hx ▸ hb)
  have hB : Body rt S σ T pool wp tb cell sc a m0 openFrame σ2 l2 ((p, nb a) :: own1) e.data := by
    have hmap : (e.data.dmem.get? (itAt tb)).isSome := D.map _ h.body.map H.task_rt fun ⟨r, hr, hin⟩ ↦ H.task_blocks ⟨r, List.mem_cons_of_mem _ hr, hin⟩
    refine ⟨hkept (Clr tb e.data) rfl D.df (fun q hq ↦ ?_) (fun q hq ↦ clr_ne hq) (by rw [clr_get, ite_eq_left rfl]), hmap⟩
    rw [clr_get]
    by_cases hx : q = itAt tb
    · rw [ite_eq_left hx]; rfl
    · rwa [ite_eq_right hx]
  have hs : Same m0 a.ps [(64, 68), (88, 96)] own1 st.data.dmem e.data.dmem := ⟨D.frame, fun b hb q hq ↦ D.held q ⟨b, hmem b hb, hq⟩ (hout hb hq), D.state⟩
  refine ⟨hpc', ⟨σ2, l2, h.step hB hs (by decide +kernel) rfl⟩, fun i hi ↦ ?_⟩
  obtain ⟨cs, d, ht, -, he⟩ := D.run
  have hq : (blocksAt m0 a.stackBuf p).Out a.stack.toArray (p + BitVec.ofNat 64 i) := inRange_lt' hi
  rw [he _ (.inr (.inr (.inr (.inr (.inr hq))))), run_tags (T := T) hp1.2.2.2.2.2 hq cs 0 d ht (.inl (Nat.zero_le _))]
  show some (bit _ (p + BitVec.ofNat 64 i - p).toNat) = _
  rw [toNat_add_ofNat_sub _ (by omega)]

/-! ## The loop -/

omit [Host] in
/-- The stack's words are still there. -/
theorem ks_now {own' : List (BitVec 64 × Nat)} {d d' : DataMem} {L : List (Nat × Nat)} (hs : Same m0 a.ps L own' d d') {cap : Nat} (ho : (a.stackBuf, 8 * cap) ∈ own') (hcap : a.stack.length ≤ cap)
    (hks : KsAt d a.stackBuf a.stack) : KsAt d' a.stackBuf a.stack :=
  Eqs.ks (fun i hi ↦ hs.held _ ho _ (inRange_lt' (show i < 8 * cap by omega))) hks

/-- **Directive 2478**: block `i` is next. -/
structure AtLoop (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (own1 : List (BitVec 64 × Nat)) (m1 : MachineData)
    (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (p : BitVec 64) (i : Nat) (m : MachineData) : Prop where
  st : St rt S σ T pool wp tb cell sc a m0 own1 m1 openFrame σ' lines own (wordsD a m0 tb p) m
  tags : Tags a p i m.dmem
  r12 : reg m .r12 = ofr m0 384
  r14 : reg m .r14 = BitVec.ofNat 64 i
  rbp : reg m .rbp = BitVec.ofNat 64 (8192 * (i - 1))

omit [Host] in
theorem add64 (x y : BitVec 64) : BinOp.add.apply .W64 x y = x + y := by
  show ext .W64 (low .W64 _ + low .W64 _) = _
  rw [ext64, low64, low64]

omit [Host] in
/-- The code's test of `bcmp`'s result, as a byte. -/
theorem test_byte (x : BitVec 64) : Sym.byteOf (if CmpOp.eq.apply .W32 (BinOp.and.apply .W32 x x) (BitVec.ofNat 64 0) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) 0 = if x.setWidth 32 = 0 then 1 else 0 := by
  have h : CmpOp.eq.apply .W32 (BinOp.and.apply .W32 x x) (BitVec.ofNat 64 0) = decide (x.setWidth 32 = 0) := by
    rw [Bool.eq_iff_iff]; simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [h]
  by_cases hx : x.setWidth 32 = 0
  · simp only [hx, decide_true, ite_true]; decide
  · simp only [hx, decide_false, Bool.false_eq_true, ite_false]; decide

/-- A tag is in no byte of the stack and is not `IN_TASK`. -/
theorem tag_off (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : Body rt S σ T pool wp tb cell sc a m0 f σ' lines own m) (hp : (p, nb a) ∈ own) {i : Nat} (hi : i < nb a) : ¬ scratchRet m0 S (p + BitVec.ofNat 64 i) :=
  h.kept.own_stk E.home hp (inRange_lt' hi)

/-- **A tag is written**, in region 1 of a leaf, at `p + i`. -/
theorem tag_lim {A : Cut2} {g : Nat → BitVec 64} {i : Nat} (hr : (A.regions g)[1]? = some (p + BitVec.ofNat 64 i, 1)) (hi : i < nb a) : LimOk A g tb [(p, nb a)] [(1, 0, 1)] := fun x hx ↦ by
  rw [List.mem_singleton.mp hx]
  refine .inr ⟨Nat.one_ne_zero, fun b n hb ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hb))
  refine ⟨Nat.le_refl _, .inr ⟨_, List.mem_singleton_self _, fun q hq ↦ ?_⟩⟩
  rw [one_eq hq]
  exact inRange_lt' hi

/-- **From 2466**: the first tag, and the loop if there is a second block. -/
theorem to_loop (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hnew : (p, nb a) ∉ own1) (h : St rt S σ T pool wp tb cell sc a m0 own1 m1 openFrame σ' lines ((p, nb a) :: own1) (wordsD a m0 tb p) st.data)
    (rbp : reg st.data .rbp = BitVec.ofNat 64 (nb a)) (hpc : st.pc = Host.addrOf (k + 2466)) :
    Eventually (step1 Host.exe) (fun e ↦ (e.pc = Host.addrOf (k + 2499) ∧ AtFin rt S σ T pool wp tb cell sc a m0 own1 m1 ((p, nb a) :: own1) p e.data) ∨
      (e.pc = Host.addrOf (k + 2478) ∧ 1 < nb a ∧ AtLoop rt S σ T pool wp tb cell sc a m0 own1 m1 σ' lines ((p, nb a) :: own1) p 1 e.data)) st := by
  obtain ⟨-, -, l1, l2, -⟩ := stack_facts E.pre
  have hnb : nb a = a.stack.length / 1024 := rfl
  have hmem : (p, nb a) ∈ (p, nb a) :: own1 := List.mem_cons_self
  let g := ghosts m0 openFrame [p, BitVec.ofNat 64 (nb a)]
  have hrs : atS.regions g = frameReg m0 openFrame 16 :: [(p, 1)] := rfl
  have hr1 : (atS.regions g)[1]? = some (p + BitVec.ofNat 64 0, 1) := by rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _]; rfl
  have tag : ∀ {lf : Leaf} {e : MachineState}, lf.S = wS.S1 ∨ lf.S = wS.S2 → lf.Holds (atS.envAt k g st.data) k e →
      (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = openFrame + 8 → writesWithin lf.S lim = true → LimOk atS g tb [(p, nb a)] lim →
        Body rt S σ T pool wp tb cell sc a m0 f' σ' lines ((p, nb a) :: own1) e.data ∧ Same m0 a.ps (frOf lim) (((p, nb a) :: own1).filter (· ∉ [(p, nb a)])) st.data.dmem e.data.dmem ∧
          ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (atS.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → e.data.dmem.get? q = st.data.dmem.get? q) →
      St rt S σ T pool wp tb cell sc a m0 own1 m1 openFrame σ' lines ((p, nb a) :: own1) (wordsD a m0 tb p) e.data ∧ Tags a p 1 e.data.dmem := fun {lf e} hlf hl hk ↦ by
    have hck : ∀ {P : SState → Prop}, P wS.S1 → P wS.S2 → P lf.S := fun h0 h1 ↦ hlf.elim (fun h ↦ h ▸ h0) fun h ↦ h ▸ h1
    obtain ⟨hb, hs, -⟩ := hk (o := 8) (f' := openFrame) [(1, 0, 1)] (hck (P := fun s ↦ s.reg .rsp = _) (by decide +kernel) (by decide +kernel)) (by omega)
      (hck (P := fun s ↦ writesWithin s _ = true) (by decide +kernel) (by decide +kernel)) (tag_lim hr1 (by omega))
    refine ⟨h.step hb (hs.weaken (L' := []) (fun b hb ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hb, decide_eq_true fun hx ↦ hnew (List.mem_singleton.mp hx ▸ hb)⟩) (by decide +kernel)) (by decide +kernel) rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    have := hl.1.mem 1 p 1 rfl 0 (by decide)
    rw [this, ProverX64V3Clmul.Whir.EqualBlocks.bit_zero]
    unfold memByte
    rw [hck (P := fun s ↦ findWrite 1 0 s.mem = some (.lit 0, 0)) (by decide +kernel) (by decide +kernel)]
    exact congrArg some (show Sym.byteOf (BitVec.ofNat 64 0) 0 = 0 by decide)
  have w := fun (o v : Nat) (hm : (o, v) ∈ wordsD a m0 tb p) ↦ (h.words (o, v) hm : OfrWord m0 o v st.data)
  have hand : BinOp.and.apply .W64 (BitVec.ofNat 64 (nb a)) (BitVec.ofNat 64 (nb a)) = BitVec.ofNat 64 (nb a) := by
    show ext .W64 (low .W64 _ &&& low .W64 _) = _
    rw [ext64, low64, BitVec.and_self]
  refine open_walk (s0 := st) (g := g) E h.body [(p, nb a)] (fun _ hb ↦ List.mem_singleton.mp hb ▸ hmem) wS rfl rfl hrs (fun r hr ↦ ?_) (List.pairwise_singleton _ _) hpc (fun r hr ↦ ?_) (fun w' hw ↦ ?_)
    (fun _ hx ↦ (nomatch hx)) (fun _ hx ↦ (nomatch hx)) ⟨trivial, trivial, trivial, trivial⟩ (.refl _) ⟨fun e hl _ hk ↦ ?_, fun e hl _ hk ↦ ?_, fun e hl _ hk ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hr]
    have := clr_own E h.body hmem (o := 0) (n := 1) (by show 0 + 1 ≤ nb a; omega) Nat.one_pos
    rwa [show off p 0 = p from BitVec.add_zero _] at this
  · simp only [atS, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h.body.kept.rsp.trans (body_rsp openFrame)
    · exact rbp
  · simp only [atS, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact word_in (n := 16) (w 264 _ (by simp [wordsD, wordsC])) (congrArg BitVec.toNat (ofr_ptr 384))
    · exact word_in (n := 16) (w 384 _ (by simp [wordsD, wordsC])) (congrArg BitVec.toNat (ofr_ptr 432))
    · exact word_in (n := 16) (w 432 p.toNat (by simp [wordsD, wordsC])) (congrArg BitVec.toNat (ptr0 p))
    · exact word_in (n := 16) (w 24 (nb a) (by simp [wordsD])) (nat64 (by omega))
  · exfalso
    have hz : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (nb a)) (BitVec.ofNat 64 (nb a))) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [hand, eq_lit (by omega) (by decide), decide_eq_true_iff] at hz
    omega
  · have hz : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (nb a)) (BitVec.ofNat 64 1) = true := hl.2.1.1
    rw [eq_lit (by omega) (by decide), decide_eq_true_iff] at hz
    obtain ⟨h1, h2⟩ := tag (.inl rfl) hl hk
    exact .done _ (.inl ⟨hl.2.2, ⟨_, _, h1⟩, by rw [hz]; exact h2⟩)
  · have hz : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (nb a)) (BitVec.ofNat 64 1) = false := hl.2.1.1
    rw [eq_lit (by omega) (by decide), decide_eq_false_iff_not] at hz
    obtain ⟨h1, h2⟩ := tag (.inr rfl) hl hk
    exact .done _ (.inr ⟨hl.2.2, by omega, h1, h2, (tmpl_reg (st := st) hl (r := .r12) (v := .ptr 0 392) (by decide +kernel)).trans (ofr_ptr 384), tmpl_reg (st := st) hl (r := .r14) (v := .lit 1) (by decide +kernel),
      tmpl_reg (st := st) hl (r := .rbp) (v := .lit 0) (by decide +kernel)⟩)

/-- **One turn of the loop.** -/
theorem loop_step (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hcmp : BcmpSpecDf Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hnew : (p, nb a) ∉ own1) {cap : Nat} (ho : (a.stackBuf, 8 * cap) ∈ own1)
    (hcap : a.stack.length ≤ cap) (hks : KsAt m1.dmem a.stackBuf a.stack) {i : Nat} (h0 : 1 ≤ i) (hi : i < nb a)
    (h : AtLoop rt S σ T pool wp tb cell sc a m0 own1 m1 σ' lines ((p, nb a) :: own1) p i st.data) (hpc : st.pc = Host.addrOf (k + 2478)) :
    Eventually (step1 Host.exe) (fun e ↦ (e.pc = Host.addrOf (k + 2499) ∧ AtFin rt S σ T pool wp tb cell sc a m0 own1 m1 ((p, nb a) :: own1) p e.data) ∨
      (e.pc = Host.addrOf (k + 2478) ∧ i + 1 < nb a ∧ AtLoop rt S σ T pool wp tb cell sc a m0 own1 m1 σ' lines ((p, nb a) :: own1) p (i + 1) e.data)) st := by
  have hF : openFrame = 18056 := rfl
  obtain ⟨-, -, l1, l2, -⟩ := stack_facts E.pre
  have hnb : nb a = a.stack.length / 1024 := rfl
  have hmem : (p, nb a) ∈ (p, nb a) :: own1 := List.mem_cons_self
  have hbs : "bcmp" ∈ runtimeSyms := bcmp_sym
  have hgot := clr_got E h.st.body hbs
  let g := ghosts m0 openFrame [gotAddr "bcmp", BitVec.ofNat 64 (nb a), BitVec.ofNat 64 i, a.stackBuf, BitVec.ofNat 64 (8192 * (i - 1)), p]
  have hrs : atL.regions g = frameReg m0 openFrame 16 :: [(gotAddr "bcmp", 8)] := rfl
  have w := fun (o v : Nat) (hm : (o, v) ∈ wordsD a m0 tb p) ↦ (h.st.words (o, v) hm : OfrWord m0 o v st.data)
  have hc : CmpOp.ult.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 (nb a)) = true := by rw [ult_lit (by omega) (by omega)]; exact decide_eq_true hi
  refine open_walk (s0 := st) (g := g) E h.st.body [] (fun _ hb ↦ (nomatch hb)) wL rfl rfl hrs (fun r hr ↦ List.mem_singleton.mp hr ▸ hgot.1) (List.pairwise_singleton _ _) hpc (fun r hr ↦ ?_) (fun w' hw ↦ ?_)
    (fun x hx ↦ ?_) (fun _ hx ↦ (nomatch hx)) ⟨trivial, rfl, trivial⟩ (.refl _) ⟨fun e hl _ hk ↦ ?_, fun e hl _ hk ↦ ?_, trivial⟩
  · simp only [atL, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h.st.body.kept.rsp.trans (body_rsp openFrame)
    · exact h.r12.trans (ofr_ptr 384).symm
    · exact h.r14
    · exact h.rbp
  · simp only [atL, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · show WordAt _ (gotAddr "bcmp" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hgot.2
    · exact word_in (n := 16) (w 384 _ (by simp [wordsD, wordsC])) (congrArg BitVec.toNat (ofr_ptr 432))
    · exact word_in (n := 16) (w 392 _ (by simp [wordsD, wordsC])) (congrArg BitVec.toNat (ofr_ptr 368))
    · exact word_in (n := 16) (w 368 a.stackBuf.toNat (by simp [wordsD, wordsC, wordsB])) rfl
    · exact word_in (n := 16) (w 376 (nb a) (by simp [wordsD, wordsC, wordsB])) (nat64 (by omega))
    · exact word_in (n := 16) (w 432 p.toNat (by simp [wordsD, wordsC])) rfl
  · rw [List.mem_singleton.mp hx]
    rfl
  · exfalso
    have hz : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 (nb a))) = true := hl.2.1.1
    rw [hc] at hz
    exact absurd hz (by decide)
  · obtain ⟨hb, hs, hq⟩ := hk (o := 0) (f' := openFrame + 8) [(0, 0, 8)] (by decide +kernel) (by omega) (by decide +kernel) fun x hx ↦ by
      rw [List.mem_singleton.mp hx]
      exact .inl ⟨rfl, by decide⟩
    have hq1 : ∀ q, ¬ scratchRet m0 S q → e.data.dmem.get? q = st.data.dmem.get? q := fun q h ↦ hq q h fun x hx h0 ↦ absurd (by rw [List.mem_singleton.mp hx]) h0
    have S1 := h.st.step hb (hs.weaken (L' := []) (fun b hb ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hb, decide_eq_true List.not_mem_nil⟩) (by decide +kernel)) (by decide +kernel) rfl
    have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, wL.S1.reg r = some v → v.eval (atL.envAt k g st.data) = x → reg e.data r = x := fun _ _ _ h hx ↦ (tmpl_reg (st := st) hl h).trans hx
    have ks1 := ks_now S1.same ho hcap hks
    have hlen := length_flatMap K_length a.stack
    have hwr : ∀ {c : Nat}, c < nb a → NoWrap (a.stackBuf + BitVec.ofNat 64 (8192 * c)) 8192 ∧ Mapped e.data.dmem (a.stackBuf + BitVec.ofNat 64 (8192 * c)) 8192 := fun {c} hc ↦ by
      have hw := ks1.1
      unfold NoWrap at hw ⊢
      refine ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, fun j hj ↦ ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ks1.2 _ (by omega)]
      rfl
    have edi : reg e.data .rdi = a.stackBuf + BitVec.ofNat 64 (8192 * i) := rg .rdi (.bin .add .W64 (.lit 8192) (.bin .add .W64 (.var 21) (.var 22))) (by decide +kernel) (by
      show BinOp.add.apply .W64 (BitVec.ofNat 64 8192) (BinOp.add.apply .W64 a.stackBuf (BitVec.ofNat 64 (8192 * (i - 1)))) = _
      rw [add64, add64, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 8192 * (i - 1) + 8192 = 8192 * i by omega])
    have esi : reg e.data .rsi = a.stackBuf + BitVec.ofNat 64 (8192 * (i - 1)) := rg .rsi (.bin .add .W64 (.var 22) (.var 21)) (by decide +kernel) ((add64 _ _).trans (BitVec.add_comm _ _))
    have e15 : reg e.data .r15 = BitVec.ofNat 64 (i + 1) := rg .r15 (.bin .add .W64 (.var 20) (.lit 1)) (by decide +kernel) (add_lit _ _)
    refine (cmp_step (N := 8192) E hcmp hSr hb hl.2.2.1 edi esi (by rw [rg .rdx (.lit 8192) (by decide +kernel) rfl]; rfl) (hwr hi).2 (hwr (by omega)).2 (hwr hi).1 (hwr (by omega)).1).bind
      fun r ⟨hpc2, hres, hsv, hb2, hs2, hq2⟩ ↦ ?_
    have S2 := S1.step hb2 (hs2.weaken (L' := []) (fun b hb ↦ List.mem_cons_of_mem _ hb) rfl) (by decide +kernel) rfl
    have hbit := ProverX64V3Clmul.Whir.EqualBlocks.bit_eq (A := blocksAt m0 a.stackBuf p) (stack := a.stack.toArray) ks1 (by omega) hi
    let g2 := ghosts m0 openFrame [reg r.data .rax, BitVec.ofNat 64 (nb a), BitVec.ofNat 64 i, BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 (8192 * (i - 1)), p, p + BitVec.ofNat 64 i]
    have hrs2 : atM.regions g2 = frameReg m0 openFrame 16 :: [(p + BitVec.ofNat 64 i, 1)] := rfl
    have w2 : OfrWord m0 24 (nb a) r.data := S2.words (24, nb a) (by simp [wordsD])
    have fin : ∀ {lf : Leaf} {z : MachineState}, lf.S = wM.S0 → lf.Holds (atM.envAt k g2 r.data) k z →
        (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = openFrame + 8 → writesWithin lf.S lim = true → LimOk atM g2 tb [(p, nb a)] lim →
          Body rt S σ T pool wp tb cell sc a m0 f' σ' lines ((p, nb a) :: own1) z.data ∧ Same m0 a.ps (frOf lim) (((p, nb a) :: own1).filter (· ∉ [(p, nb a)])) r.data.dmem z.data.dmem ∧
            ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (atM.regions g2)[p.1]? = some (b, n) → ¬ InRange b n q) → z.data.dmem.get? q = r.data.dmem.get? q) →
        AtLoop rt S σ T pool wp tb cell sc a m0 own1 m1 σ' lines ((p, nb a) :: own1) p (i + 1) z.data := fun {lf z} hlf hl hk ↦ by
      obtain ⟨hb, hs, hq⟩ := hk (o := 8) (f' := openFrame) [(1, 0, 1)] (by rw [hlf]; decide +kernel) (by omega) (by rw [hlf]; decide +kernel) (tag_lim rfl hi)
      refine ⟨S2.step hb (hs.weaken (L' := []) (fun b hb ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hb, decide_eq_true fun hx ↦ hnew (List.mem_singleton.mp hx ▸ hb)⟩) (by decide +kernel)) (by decide +kernel) rfl,
        fun j hj ↦ ?_, (tmpl_reg (st := r) hl (r := .r12) (v := .ptr 0 392) (by rw [hlf]; decide +kernel)).trans (ofr_ptr 384), tmpl_reg (st := r) hl (r := .r14) (v := .var 21) (by rw [hlf]; decide +kernel),
        (tmpl_reg (st := r) hl (r := .rbp) (v := .bin .add .W64 (.lit 8192) (.var 22)) (by rw [hlf]; decide +kernel)).trans ((add_lit _ _).trans (by rw [show 8192 + 8192 * (i - 1) = 8192 * (i + 1 - 1) by omega]))⟩
      by_cases hij : j = i
      · subst hij
        have := hl.1.mem 1 (p + BitVec.ofNat 64 j) 1 rfl 0 (by decide)
        rw [show p + BitVec.ofNat 64 j + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 j from BitVec.add_zero _] at this
        rw [this]
        unfold memByte
        rw [show findWrite 1 0 lf.S.mem = some (.ite (.cmp .eq .W32 (.bin .and .W32 (.var 18) (.var 18)) (.lit 0)) (.lit 1) (.lit 0), 0) by rw [hlf]; decide +kernel]
        refine congrArg some ((test_byte (reg r.data .rax)).trans ?_)
        rw [hbit]
        by_cases hx : (reg r.data .rax).setWidth 32 = 0
        · rw [ite_eq_left hx]
          exact (ite_eq_left (hres.mp hx)).symm
        · rw [ite_eq_right hx]
          exact (ite_eq_right fun hy ↦ hx (hres.mpr hy)).symm
      · have hns := tag_off E h.st.body hmem (show j < nb a by omega)
        rw [hq _ hns fun x hx _ b n hb hin ↦ ?_, hq2 _ hns, hq1 _ hns, h.tags j (by omega)]
        rw [List.mem_singleton.mp hx] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (p + BitVec.ofNat 64 i, 1) = some (b, n) from hb))
        have := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp (one_eq hin))
        rw [nat64 (by omega), nat64 (by omega)] at this
        exact hij this
    have hz : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.var 19) (.var 21))).eval (atM.envAt k g2 r.data) = b → b = !decide (nb a = i + 1) := fun h ↦ by
      rw [← h]
      show (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (nb a)) (BitVec.ofNat 64 (i + 1))) = _
      rw [eq_lit (by omega) (by omega)]
    refine open_walk (s0 := r) (g := g2) E hb2 [(p, nb a)] (fun _ hb ↦ List.mem_singleton.mp hb ▸ hmem) wM rfl rfl hrs2 (fun r hr ↦ ?_) (List.pairwise_singleton _ _) (hpc2.trans hl.2.2.2) (fun r hr ↦ ?_) (fun w' hw ↦ ?_)
      (fun _ hx ↦ (nomatch hx)) (fun x hx ↦ ?_) ⟨trivial, trivial, trivial⟩ (.refl _) ⟨fun z hl _ hk ↦ ?_, fun z hl _ hk ↦ ?_, trivial⟩
    · rw [List.mem_singleton.mp hr]
      exact clr_own E hb2 hmem (o := i) (n := 1) hi Nat.one_pos
    · simp only [atM, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hb2.kept.rsp.trans (body_rsp openFrame)
      · rfl
      · exact (hsv .r12 rfl).trans (rg .r12 (.ptr 0 392) (by decide +kernel) rfl)
      · exact (hsv .rbx rfl).trans (rg .rbx (.var 23) (by decide +kernel) rfl)
      · exact (hsv .r14 rfl).trans (rg .r14 (.var 20) (by decide +kernel) rfl)
      · exact (hsv .r15 rfl).trans e15
      · exact (hsv .rbp rfl).trans (rg .rbp (.var 22) (by decide +kernel) rfl)
    · rw [List.mem_singleton.mp hw]
      exact word_in (n := 16) w2 (nat64 (by omega))
    · rw [List.mem_singleton.mp hx]
      exact (add64 _ _).trans (ptr0 _).symm
    · have := hz hl.2.1.1
      have hne : nb a ≠ i + 1 := by simpa using this
      exact .done _ (.inr ⟨hl.2.2, by omega, fin rfl hl hk⟩)
    · have := hz hl.2.1.1
      have he : nb a = i + 1 := by simpa using this
      have hL := fin rfl hl hk
      exact .done _ (.inl ⟨hl.2.2, ⟨_, _, hL.st⟩, by rw [he]; exact hL.tags⟩)

/-- **The loop.** -/
theorem loop_all (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hcmp : BcmpSpecDf Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hnew : (p, nb a) ∉ own1) {cap : Nat} (ho : (a.stackBuf, 8 * cap) ∈ own1)
    (hcap : a.stack.length ≤ cap) (hks : KsAt m1.dmem a.stackBuf a.stack) : ∀ (n i : Nat), n + i = nb a → 1 ≤ i → i < nb a → ∀ st : MachineState,
    AtLoop rt S σ T pool wp tb cell sc a m0 own1 m1 σ' lines ((p, nb a) :: own1) p i st.data → st.pc = Host.addrOf (k + 2478) →
    Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf (k + 2499) ∧ AtFin rt S σ T pool wp tb cell sc a m0 own1 m1 ((p, nb a) :: own1) p e.data) st
  | 0, i, hn, _, hi, _, _, _ => absurd hi (by omega)
  | n + 1, i, hn, h0, hi, st, h, hpc => (loop_step E hcmp hSr hnew ho hcap hks h0 hi h hpc).bind fun e he ↦ by
    rcases he with he | ⟨h1, h2, h3⟩
    · exact .done _ he
    · exact loop_all E hcmp hSr hnew ho hcap hks n (i + 1) (by omega) (by omega) h2 e h3 h1

/-! ## The empty terms -/

omit [Host] in
theorem off_ofr (x y : Nat) : off (ofr m0 x) y = ofr m0 (x + y) := by rw [ofr, ofr, off, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- An empty `Vec` that has no buffer. -/
theorem vec_nil {α : Type} {elem : BitVec 64 → α → Prop} {d : DataMem} {o size : Nat} (h0 : WordAt d (ofr m0 o) 8 0) (h1 : WordAt d (ofr m0 (o + 8)) 8 8) (h2 : WordAt d (ofr m0 (o + 16)) 8 0) :
    VecOfAt d (ofr m0 o) 8 size 8 elem [] ∧ vecBlock d (ofr m0 o) size = [] := by
  have us : ∀ {b : BitVec 64} {v : Nat}, WordAt d b 8 v → v < 2 ^ 64 → UsizeAt d b v := ProverAsm.Bus.X64.usizeAt_of_wordAt
  refine ⟨⟨⟨0, us h0 (by decide), Nat.le_refl _, by decide⟩, by rw [off_ofr]; exact us h1 (by decide), by rw [off_ofr]; exact us h2 (Nat.two_pow_pos 64), by decide, by decide, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, ?_⟩
  · show (8 : BitVec 64).toNat + size * 0 ≤ 2 ^ 64
    rw [Nat.mul_zero]
    decide
  · unfold vecBlock
    rw [h0.2, ite_eq_left rfl]

/-- **From 2499 to 2532.** -/
theorem to_empty (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {e pt pw : BitVec 64 × Nat} {ct cw : Nat} (h : AtRings rt S σ T pool wp tb cell sc a m0 σ' own1 m1 e pt pw ct cw) (hp : p ≠ 0)
    (hnew : (p, nb a) ∉ own1) (hF : AtFin rt S σ T pool wp tb cell sc a m0 own1 m1 ((p, nb a) :: own1) p st.data) (hpc : st.pc = Host.addrOf (k + 2499)) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = Host.addrOf (k + 2532) ∧ ∃ σ2 l2, AtEmpty rt S σ T pool wp tb cell sc a m0 σ2 ((p, nb a) :: own1) z.data l2 e pt pw ct cw) st := by
  have hFr : openFrame = 18056 := rfl
  have H := E.home
  have hS := E.stack
  obtain ⟨b1, b2, l1, l2, -⟩ := stack_facts E.pre
  have hnb : nb a = a.stack.length / 1024 := rfl
  obtain ⟨⟨σ2, lns, h2⟩, htags⟩ := hF
  have hmem : (p, nb a) ∈ (p, nb a) :: own1 := List.mem_cons_self
  let g := ghosts m0 openFrame [itAt tb, a.stackVec, BitVec.ofNat 64 a.μ, BitVec.ofNat 64 (a.μ - 6), BitVec.ofNat 64 10, BitVec.ofNat 64 (nb a), p]
  have hrs : atE.regions g = frameReg m0 openFrame 16 :: [(itAt tb, 1)] := rfl
  have w := fun (o v : Nat) (hm : (o, v) ∈ wordsD a m0 tb p) ↦ (h2.words (o, v) hm : OfrWord m0 o v st.data)
  have w16 : OfrWord m0 16 a.stackVec.toNat st.data := h2.same.word (by decide +kernel) (by decide) (h.mid.words (16, a.stackVec.toNat) (by simp [openLate]))
  have w72 : OfrWord m0 72 a.μ st.data := h2.same.word (by decide +kernel) (by decide) (h.mid.words (72, a.μ) (by simp [openLate]))
  refine open_walk (s0 := st) (g := g) E h2.body [] (fun _ hb ↦ (nomatch hb)) wE rfl rfl hrs (fun r hr ↦ List.mem_singleton.mp hr ▸ clr_task E h2.body) (List.pairwise_singleton _ _) hpc (fun r hr ↦ ?_) (fun w' hw ↦ ?_)
    (fun _ hx ↦ (nomatch hx)) (fun _ hx ↦ (nomatch hx)) ⟨trivial, trivial⟩ (.refl _) ⟨fun z hl _ hk ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hr]
    exact h2.body.kept.rsp.trans (body_rsp openFrame)
  · simp only [atE, tmpl, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact word_in (n := 16) (w 56 (itAt tb).toNat (by simp [wordsD])) (congrArg BitVec.toNat (ptr0 (itAt tb)))
    · exact word_in (n := 16) w16 rfl
    · exact word_in (n := 16) w72 (nat64 (by omega))
    · exact word_in (n := 16) (w 120 _ (by simp [wordsD, wordsC, wordsB])) (nat64 (by omega))
    · exact word_in (n := 16) (x := BitVec.ofNat 64 10) (w 96 _ (by simp [wordsD, wordsC, wordsB])) rfl
    · exact word_in (n := 16) (w 24 (nb a) (by simp [wordsD])) (nat64 (by omega))
    · exact word_in (n := 16) (w 32 p.toNat (by simp [wordsD, wordsC])) rfl
    · exact word_in (n := 16) (x := BitVec.ofNat 64 0) (w 10280 _ (by simp [wordsD, wordsC, wordsB])) rfl
    · exact word_in (n := 16) (x := BitVec.ofNat 64 8) (w 10288 _ (by simp [wordsD, wordsC, wordsB])) rfl
    · exact word_in (n := 16) (x := BitVec.ofNat 64 0) (w 10296 _ (by simp [wordsD, wordsC, wordsB])) rfl
    · exact word_in (n := 16) (x := BitVec.ofNat 64 0) (w 640 _ (by simp [wordsD, wordsC, wordsB])) rfl
    · exact word_in (n := 16) (x := BitVec.ofNat 64 8) (w 648 _ (by simp [wordsD, wordsC, wordsB])) rfl
    · exact word_in (n := 16) (x := BitVec.ofNat 64 0) (w 656 _ (by simp [wordsD, wordsC, wordsB])) rfl
  · obtain ⟨hb, hs, hq⟩ := hk (o := 8) (f' := openFrame) [(0, 5256, 5392), (0, 11872, 11896), (1, 0, 1)] (by decide +kernel) (by omega) (by decide +kernel) fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact .inl ⟨rfl, by decide⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨by decide, fun b n hb ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (itAt tb, 1) = some (b, n) from hb))
          exact ⟨Nat.le_refl _, .inl ⟨rfl, rfl⟩⟩⟩
    have S3 := h2.step hb (hs.weaken (L' := [(5248, 5384), (11864, 11888)]) (fun b hb ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hb, decide_eq_true List.not_mem_nil⟩) (by decide +kernel)) (by decide +kernel) rfl
    have h0 : z.data.dmem.get? (itAt tb) = some 0 := by
      have := hl.1.mem 1 (itAt tb) 1 rfl 0 (by decide)
      rw [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _] at this
      rw [this]
      unfold memByte
      rw [show findWrite 1 0 wE.S0.mem = some (.lit 0, 0) by decide +kernel]
      exact congrArg some (show Sym.byteOf (BitVec.ofNat 64 0) 0 = 0 by decide)
    have hkept := kept_of_clr H (by omega) hb h0
    have word : ∀ (o : Nat) (v : Sym) {x : BitVec 64} {n : Nat}, hasWord atE wE.S0 0 (o + 8) v = true → v.eval (atE.envAt k g st.data) = x → x.toNat = n → OfrWord m0 o n z.data := fun o v x n h hx hn ↦ by
      have := tmpl_word (st := st) hrs hl h
      rwa [hx, hn] at this
    have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, wE.S0.reg r = some v → v.eval (atE.envAt k g st.data) = x → reg z.data r = x := fun _ _ _ h hx ↦ (tmpl_reg (st := st) hl h).trans hx
    have zero : ∀ o, hasWord atE wE.S0 0 (o + 8) (.lit 0) = true → WordAt z.data.dmem (ofr m0 o) 8 0 := fun o h ↦ word o (.lit 0) h rfl rfl
    have eight : ∀ o, hasWord atE wE.S0 0 (o + 8) (.lit 8) = true → WordAt z.data.dmem (ofr m0 o) 8 8 := fun o h ↦ word o (.lit 8) h rfl rfl
    have v1 := fun {α : Type} (elem : BitVec 64 → α → Prop) ↦ vec_nil (m0 := m0) (o := 5248) (size := 24) (elem := elem) (zero _ (by decide +kernel)) (eight _ (by decide +kernel)) (zero _ (by decide +kernel))
    have v2 := fun {α : Type} (elem : BitVec 64 → α → Prop) ↦ vec_nil (m0 := m0) (o := 5272) (size := 16) (elem := elem) (zero _ (by decide +kernel)) (eight _ (by decide +kernel)) (zero _ (by decide +kernel))
    have v3 := fun {α : Type} (elem : BitVec 64 → α → Prop) ↦ vec_nil (m0 := m0) (o := 5296) (size := 120) (elem := elem) (zero _ (by decide +kernel)) (eight _ (by decide +kernel)) (zero _ (by decide +kernel))
    have v4 := fun {α : Type} (elem : BitVec 64 → α → Prop) ↦ vec_nil (m0 := m0) (o := 5320) (size := 120) (elem := elem) (zero _ (by decide +kernel)) (eight _ (by decide +kernel)) (zero _ (by decide +kernel))
    have v6 := fun {α : Type} (elem : BitVec 64 → α → Prop) ↦ vec_nil (m0 := m0) (o := 11864) (size := 24) (elem := elem) (zero _ (by decide +kernel)) (eight _ (by decide +kernel)) (zero _ (by decide +kernel))
    have c1 : OfrWord m0 5344 (nb a) z.data := word 5344 (.var 23) (by decide +kernel) rfl (nat64 (by omega))
    have c2 : OfrWord m0 5352 p.toNat z.data := word 5352 (.var 24) (by decide +kernel) rfl rfl
    have c3 : OfrWord m0 5360 (nb a) z.data := word 5360 (.var 23) (by decide +kernel) rfl (nat64 (by omega))
    have c4 : OfrWord m0 5368 (a.μ - 6) z.data := word 5368 (.var 21) (by decide +kernel) rfl (nat64 (by omega))
    have c5 : OfrWord m0 5376 10 z.data := word 5376 (.var 22) (by decide +kernel) rfl rfl
    have us : ∀ {b : BitVec 64} {v : Nat}, WordAt z.data.dmem b 8 v → v < 2 ^ 64 → UsizeAt z.data.dmem b v := ProverAsm.Bus.X64.usizeAt_of_wordAt
    have hbusy : builtBlocks m0 z.data 0 0 = [(p, nb a)] := by
      unfold builtBlocks termsBlocks
      have h5 : vecBlock z.data.dmem (ofr m0 5344) 1 = [(p, nb a)] := by
        unfold vecBlock
        rw [c1.2, off_ofr, c2.2, ite_eq_right (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.one_mul]
      simp only [off_ofr, Nat.reduceAdd]
      rw [(v1 (EAt z.data.dmem)).2, (v2 (EAt z.data.dmem)).2, (v3 (EAt z.data.dmem)).2, (v4 (EAt z.data.dmem)).2, h5, (v6 (EAt z.data.dmem)).2]
      rfl
    have hsz : (equalBlocks a.stack.toArray).size = nb a := by
      unfold equalBlocks
      rw [Array.size_ofFn]
      rfl
    have hp1 := own_live hkept hmem
    have htag : Tags a p (nb a) z.data.dmem := fun i hi ↦ (hq _ (tag_off E h2.body hmem hi) fun x hx h0 b n hb hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact h0 rfl
      · exact h0 rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (itAt tb, 1) = some (b, n) from hb))
        exact own_task E h2.body hmem (inRange_lt' hi) (one_eq hin)).trans (htags i hi)
    have hv5 : VecOfAt z.data.dmem (ofr m0 5344) p 1 1 (BoolAt z.data.dmem) (equalBlocks a.stack.toArray).toList := by
      have hlen : (equalBlocks a.stack.toArray).toList.length = nb a := by rw [Array.length_toList, hsz]
      refine ⟨⟨nb a, us c1 (by omega), by rw [hlen], by omega⟩, by rw [off_ofr]; exact us c2 p.isLt, by rw [off_ofr, hlen]; exact us c3 (by omega), hp, Nat.mod_one _, by rw [hlen, Nat.one_mul]; exact hp1.2.1, fun i hi ↦ ?_⟩
      rw [hlen] at hi
      intro j hj
      obtain rfl : j = 0 := by simpa using hj
      rw [Nat.one_mul, off, show p + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 i from BitVec.add_zero _, htag i hi]
      unfold bit
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; exact hi)]
      rfl
    have hmid := h.mid.step (more' := varWords a ++ midWords a pw) (busy' := builtBlocks m0 z.data 0 0) hkept (S3.same.weaken (L' := LB) (fun b hb ↦ (List.mem_filter.mp hb).1) (by decide +kernel)) (by decide +kernel)
      (fun b hb _ ↦ List.mem_cons_of_mem _ hb) (by rw [hbusy]; exact fun b hb ↦ List.mem_singleton.mp hb ▸ hmem) (by rw [hbusy]; exact List.nodup_singleton _)
      (by rw [hbusy]; exact fun b hb ↦ .inr (List.mem_singleton.mp hb ▸ hnew)) fun x hx ↦ by
        rcases List.mem_append.mp hx with hx | hx
        · simp only [varWords, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact S3.words (96, 10) (by simp [wordsD, wordsC, wordsB])
          · exact S3.words (120, a.μ - 6) (by simp [wordsD, wordsC, wordsB])
        · exact S3.same.words (ws := midWords a pw) rfl (fun x hx ↦ h.mid.more x (List.mem_cons_of_mem _ hx)) x hx
    refine .done _ ⟨hl.2.2, σ2, lns, hmid, ⟨⟨_, (v1 _).1⟩, ⟨_, by rw [off_ofr]; exact (v2 _).1⟩, ⟨_, by rw [off_ofr]; exact (v3 _).1⟩, ⟨_, by rw [off_ofr]; exact (v4 _).1⟩, ⟨p, by rw [off_ofr]; exact hv5⟩,
      by rw [off_ofr]; exact us c4 (show a.μ - 6 < 2 ^ 64 by omega), by rw [off_ofr]; exact us c5 (show 10 < 2 ^ 64 by decide)⟩, ⟨_, (v6 _).1⟩, rg .r15 (.var 19) (by decide +kernel) rfl, ?_, ?_, ?_, ?_, eight 5256 (by decide +kernel)⟩
    · rw [rg .rbx (.var 21) (x := BitVec.ofNat 64 (a.μ - 6)) (by decide +kernel) rfl, nat64 (by omega)]
      rfl
    · rw [rg .rcx (.lit 9223372036854775808) (by decide +kernel) rfl]
      rfl
    · rw [rg .rdx (.var 20) (x := BitVec.ofNat 64 a.μ) (by decide +kernel) rfl, nat64 (by omega)]
    · rw [rg .rsi (.var 22) (by decide +kernel) rfl]
      rfl

/-! ## The whole stretch -/

/-- **From directive 2271 to directive 2532**: the terms are empty but for the tags of the stack's blocks, or a refused allocation ends the process. `Sr` is the stack of the C library's functions, `Sd` that of a
claim. -/
public theorem blocks_open {ke : Nat} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hke : Placed ProverX64V3Clmul.Whir.EqualBlocksClosure0Closure0.code ke) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hcmp : BcmpSpecDf Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : ProverX64V3Clmul.Whir.EqualBlocks.frame + rt.budget ≤ Sd)
    (hSd : Sd + drainFrame + 8 + openFrame ≤ S) {e pt pw : BitVec 64 × Nat} {ct cw : Nat} (h : AtRings rt S σ T pool wp tb cell sc a m0 σ' own1 st.data e pt pw ct cw) (hpc : st.pc = Host.addrOf (k + 2271))
    (hr0 : Reaches s0 st) : Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨
      (z.pc = Host.addrOf (k + 2532) ∧ ∃ σ2 own2 l2, AtEmpty rt S σ T pool wp tb cell sc a m0 σ2 own2 z.data l2 e pt pw ct cw)) st := by
  have H := E.home
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨-, -, -, -, -, cap, ho, hcap, hks, -⟩ := stack_facts E.pre
  have hks1 : KsAt st.data.dmem a.stackBuf a.stack := Eqs.ks (fun i hi ↦ h.mid.same _ ho _ (inRange_lt' (show i < 8 * cap by omega))) hks
  have ho1 := h.mid.owned _ ho
  refine (to_tls (calls := calls) E hmal hSr h hpc hr0).bind fun x hx ↦ ?_
  rcases hx with hx | ⟨p, σ1, hnew, hp, x1, x2, x3, x4, x5, x6, hit⟩
  · exact .done _ (.inl hx)
  have hmem : ∀ b ∈ own1, b ∈ (p, nb a) :: own1 := fun _ h ↦ List.mem_cons_of_mem _ h
  have hR := ro_of E.pre E.img
  have hti : (addrOf inTaskTlsIndexLabel, 16) ∈ openReadOnly :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))))
  have htx : TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel) := by
    obtain ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, t1, t2, -⟩, -⟩ := E.pre
    exact ⟨t1, (hR.off _ hti).1.1, t2⟩
  have hk1 := kept_of_clr H (by omega) x6.body hit
  refine tls_step (ts := openReadOnly) H E.args htls hplt hSr (by decide) (by decide) hk1 x1 hR (t := addrOf inTaskTlsIndexLabel) hti htx x3 fun y σ2 y1 y2 y3 y4 y5 y6 y7 ↦ ?_
  have S2 := x6.step (kept_clr H (by omega) y3) ⟨y5, y6.sub hmem, y7⟩ (by decide +kernel) rfl
  refine (from_tls E S2 hmem (task_zero y3.inTask) (y1.trans x2) y2 ((y4 .rbp rfl).trans x4) ((y4 .r14 rfl).trans x5)).bind fun z ⟨z1, z2, z3⟩ ↦ ?_
  have fin : Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf (k + 2499) ∧ AtFin rt S σ T pool wp tb cell sc a m0 own1 st.data ((p, nb a) :: own1) p e.data) z := by
    rcases z1 with z1 | ⟨z1, hT⟩
    · refine (to_loop E hnew z3 z2 z1).bind fun u hu ↦ ?_
      rcases hu with hu | ⟨u1, u2, u3⟩
      · exact .done _ hu
      · exact loop_all E hcmp hSr hnew ho1 hcap hks1 (nb a - 1) 1 (by omega) (Nat.le_refl _) u2 u u3 u1
    · exact pool_tags E hke hd hbud hSd hT ho1 hcap hnew z3 (ks_now z3.same ho1 hcap hks1) z2 z1
  exact fin.bind fun u ⟨u1, u2⟩ ↦ (to_empty E h hp hnew u2 u1).mono fun v ⟨v1, v2⟩ ↦ .inr ⟨v1, let ⟨s, l, hv⟩ := v2; ⟨s, _, l, hv⟩⟩

end

#guard_axioms blocks_open

end

end ProverAsm.Whir.Open.Blocks
