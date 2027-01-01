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
    (hpc : st.pc = Host.addrOf (k + 2316)) : Eventually (step1 Host.exe) (fun e ↦ (p = 0 ∧ FailStop e) ∨
      (p ≠ 0 ∧ e.pc = Kraken.label! "__tls_get_addr@PLT" ∧ retOf e.data = Host.addrOf (k + 2340) ∧ reg e.data .rdi = addrOf inTaskTlsIndexLabel ∧ reg e.data .rbp = BitVec.ofNat 64 (nb a) ∧
        reg e.data .r14 = BitVec.ofNat 64 a.stack.length ∧ St rt S σ T pool wp tb cell sc a m0 own1 m1 (openFrame + 8) σ' sc.lines own (wordsC a m0 p) e.data)) st := by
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
    obtain ⟨hb, hs, -⟩ := hk (o := 0) (f' := openFrame + 8) [(0, 0, 8), (0, 40, 48), (0, 272, 280), (0, 392, 408), (0, 440, 448)] (by decide +kernel) (by omega) (by decide +kernel) fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨rfl, by decide⟩
    have word : ∀ (o : Nat) (v : Sym) {x : BitVec 64}, hasWord atB wB.S0 0 (o + 8) v = true → v.eval (atB.envAt k (ghosts m0 openFrame [p, BitVec.ofNat 64 (nb a), reg st.data .rbx, BitVec.ofNat 64 a.stack.length]) st.data) = x →
        OfrWord m0 o x.toNat e.data := fun o v x h hx ↦ by
      have := tmpl_word (st := st) hrs hl h
      rwa [hx] at this
    have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, wB.S0.reg r = some v → v.eval (atB.envAt k (ghosts m0 openFrame [p, BitVec.ofNat 64 (nb a), reg st.data .rbx, BitVec.ofNat 64 a.stack.length]) st.data) = x → reg e.data r = x :=
      fun _ _ _ h hx ↦ (tmpl_reg (st := st) hl h).trans hx
    refine .done _ (.inr ⟨h0, hl.2.2.1, hl.2.2.2, rg .rdi (.label inTaskTlsIndexLabel) (by decide +kernel) rfl, rg .rbp (.var 19) (by decide +kernel) rfl, rg .r14 (.var 21) (by decide +kernel) rfl, ?_⟩)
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
        reg e.data .r14 = BitVec.ofNat 64 a.stack.length ∧ St rt S σ T pool wp tb cell sc a m0 own1 st.data (openFrame + 8) σ2 sc.lines ((p, nb a) :: own1) (wordsC a m0 p) e.data) st := by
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
    rcases hx with ⟨h0, hk2⟩ | ⟨h0, -, hnew, hk2⟩
    · have hM : AtMal rt S σ T pool wp tb cell sc a m0 own1 st.data σ2 own1 0 r.data := ⟨S1.step (kept_clr H (by omega) hk2) hsame2 (by decide +kernel) rfl, h0, (hstay.1 .rbp rfl).trans rbp, (hstay.1 .r14 rfl).trans r14⟩
      refine (eventually_reaches (from_malloc E (fun _ h ↦ h) hM (hpc2.trans hl.2.2.2))).mono fun z ⟨hz, hrz⟩ ↦ ?_
      rcases hz with ⟨-, hz⟩ | ⟨hz, -⟩
      · exact .inl (malloc_refused (by decide +kernel) hre hl.2.2.1 hl.2.2.2 her hpc2 hsp2 h0 hrz hz)
      · exact absurd rfl hz
    · have hM : AtMal rt S σ T pool wp tb cell sc a m0 own1 st.data σ2 ((reg r.data .rax, nb a) :: own1) (reg r.data .rax) r.data :=
        ⟨S1.step (kept_clr H (by omega) hk2) hsame2 (by decide +kernel) rfl, rfl, (hstay.1 .rbp rfl).trans rbp, (hstay.1 .r14 rfl).trans r14⟩
      refine (from_malloc E (fun _ h ↦ List.mem_cons_of_mem _ h) hM (hpc2.trans hl.2.2.2)).mono fun z hz ↦ ?_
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

end

end

end ProverAsm.Whir.Open.Blocks
