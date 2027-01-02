module

public import ProverAsm.Bus.X64.Table.Jobs.HeadTask
public import ProverAsm.Runtime.ClaimTls
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageClosure0Closure1
public meta import ProverAsm.Bus.X64.Table.Jobs.HeadTask
public meta import ProverAsm.Runtime.ClaimTls
import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: the claim's front and its return

`drain_into_slots` saves the caller's registers, asks for its thread's number (`entry_call`), finds its worker's slot (`find_slot`), which it fills with zeros the
first time (`zero_slot`), and loads the two accumulators (`load_slot`). After the last task it returns (`leave_step`).
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb coef half)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (MemsetR)
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- Where the caller's registers are in the frame. -/
def savedO : List (Reg64 × Nat) := [(.rbx, 2032), (.r12, 2040), (.r13, 2048), (.r14, 2056), (.r15, 2064), (.rbp, 2072)]

/-- The frame keeps the caller's registers and the return address. -/
structure Saves (x : Cx) (d : MachineData) : Prop where
  regs : ∀ q ∈ savedO, rdF x d (.mem 0 q.2) = reg x.m0 q.1
  ret : rdF x d (.mem 0 2080) = word x.m0.dmem (rspOf x.m0)

/-- The job's words on the way to the slot. -/
structure Ft where
  data : BitVec 64
  view : BitVec 64
  run : BitVec 64
  slots : BitVec 64
  num : BitVec 64
  T : Nat
  wk : Nat

/-- What the front finds in memory. -/
structure FtMem [Kraken.Labels] (x : Cx) (h : Hd) (f : Ft) : Prop where
  oD : Obj x f.data 16
  oV : Obj x f.view 24
  oR : Obj x (off f.run 16) 8
  oN : Obj x f.num 8
  oG : Obj x (gotAddr "memset") 8
  oS : WObj x h.sl 800
  d0 : WAt x.m0.dmem f.data 0 f.view
  d8 : WAt x.m0.dmem f.data 8 f.run
  v0 : WAt x.m0.dmem f.view 0 f.slots
  v8 : WAt x.m0.dmem f.view 8 (BitVec.ofNat 64 1)
  v16 : WAt x.m0.dmem f.view 16 (BitVec.ofNat 64 f.T)
  r0 : WAt x.m0.dmem (off f.run 16) 0 h.mrc
  n0 : WAt x.m0.dmem f.num 0 (BitVec.ofNat 64 f.wk)
  g0 : WAt x.m0.dmem (gotAddr "memset") 0 (Kraken.label! "memset").toBitVec
  wkLt : f.wk < f.T
  tLt : f.T < 2 ^ 64
  sl : h.sl = off f.slots (896 * f.wk)
  aS : h.sl.toNat % 32 = 0

def ep0 : Ph where
  sizes := [2088, 16]
  ro := [1]
  regs := [(.rsp, .ptr 0 2080), (.rdi, .ptr 1 0)]
  lim := [(0, 0, 32), (0, 2032, 2080)]

def slS : Sym := .bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.bin .mul .W64 (.load 4 0 8) (.load 2 8 8)) (.lit 896))

/-- The environment, the view of the slots, the closure's word, the thread's number and the slot. -/
def bp : Ph where
  sizes := [2088, 16, 24, 8, 8, 800]
  ro := [1, 2, 3, 4]
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rbx, .ptr 2 0)]
  aliases := [(.load 1 8 8, 3, -16), (.bin .add .W64 (.reg .rax) (.label workerIdDtpoffLabel), 4, 0), (slS, 5, 0)]
  lim := []

def subS : Sym := .bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 4 0 8) (.load 2 8 8))
def leftS : Sym := .ite (.not (.cmp .ult .W64 subS (.load 2 8 8))) (.load 2 8 8) subS
def tagB : SBool := .cmp .eq .W8 (.load 5 0 1) (.lit 0)

def slotOk (j : Nat) (b : Bool) : Bool :=
  goes bp [30, 36, 1364] 14 j [.rax, .rbx, .rcx, .rdx, .r15] [(.r15, slS), (.rbx, .load 3 0 8)] [] [(zeroB leftS, true), (.not tagB, b)]

/-- The first claim of a worker zeroes the slot. -/
def zp : Ph where
  sizes := [2088, 8, 800]
  ro := [1]
  labels := [(gotLabel "memset", 1)]
  words := [⟨1, 0, 8, .label "memset"⟩]
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 2 0)]
  lim := [(0, 0, 8), (2, 0, 1)]

/-- The slot is region `1`. -/
def lp : Ph where
  sizes := [2088, 800]
  ro := []
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]
  bounds := [alignFact 1 32]
  lim := [(0, 216, 224), (0, 872, 1384), (0, 1544, 1800)]

/-- The accumulators' words in the slot, by their places in the frame. -/
def slTab (loc : Nat → Nat → Bool → Loc) (o : Nat) : List (Loc × Sym) :=
  (List.range 8).flatMap fun l ↦ (List.range 3).flatMap fun c ↦ [false, true].map fun g ↦ (loc l c g, .load 1 (o + prodO l c g) 8)

def loadOk : Bool := goes lp [95, 1329] 36 95 [] [] ((.mem 0 216, .reg .rbx) :: (slTab accA 32 ++ slTab accB 416)) [(.not (.cmp .ult .W64 (.reg .r14) (.load 0 24 8)), true)]

def nextB : SBool := .cmp .eq .W64 (.bin .add .W64 (.load 0 224 8) (.lit 1)) (.load 0 24 8)
def nextOk : Bool :=
  goes cp [95, 1329] 89 95 [.rbx, .r14] [(.rbx, .load 0 216 8), (.r14, .bin .add .W64 (.load 0 224 8) (.lit 1))] [] [(nextB, true)] &&
    goes cp [95, 1329] 89 1329 [.rbx, .r14] [(.rbx, .load 0 216 8), (.r14, .bin .add .W64 (.load 0 224 8) (.lit 1))] [] [(nextB, false)]

end

sym_walk w0 := run code (jumpTable code) [14] 0 (ep0.S [])

theorem w0_places : (∀ q ∈ savedO, symAt w0.S0 (.mem 0 q.2) = some (.reg q.1)) ∧ symAt w0.S0 (.mem 0 2080) = some (.load 0 2080 8) ∧ symAt w0.S0 (.mem 0 24) = some (.reg .rdx) := by decide +kernel

public section

theorem front_ok : (slotOk 36 false && slotOk 30 true && loadOk && nextOk) = true := by decide +kernel

/-- A place's word, in any environment of its regions. -/
theorem word_match [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hwf : env.WFRo) (hm : Match env S d) {r o n : Nat} {a : BitVec 64} (hb : env.regions[r]? = some (a, n))
    {s : Sym} (hs : symAt S (.mem r o) = some s) : word d.dmem (a + BitVec.ofNat 64 o) = s.eval env := by
  simp only [symAt] at hs
  split at hs
  · rename_i n' hn
    split at hs
    · rename_i hle
      cases hs
      obtain ⟨a', ha⟩ := hm.regions r n' hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hb))
      have h1 := (hm.loadSym_ro hwf ha hle (by omega)).1
      unfold word
      rw [h1]
      show BitVec.ofInt 64 ((BitVec.toNat _ : Nat) : Int) = _
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · cases hs
  · cases hs

theorem zeroU_half (l c : Nat) (g : Bool) : half g (coef (zeroU l) c) = 0 := by
  rcases c with _ | _ | c <;> cases g <;> first | rfl | (show (0#128 >>> 64).setWidth 64 = 0; decide)

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {h : Hd} {f : Ft}

/-- **To the call of `__tls_get_addr`.** -/
theorem entry_call (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (hg : Good x) (hf : x.fsz = 2080) (hst : st.data = x.m0) (hpc : st.pc = Host.addrOf (k + 0))
    {data view : BitVec 64} (hdi : reg x.m0 .rdi = data) (oD : Obj x data 16) (d0 : WAt x.m0.dmem data 0 view) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Kraken.label! "__tls_get_addr@PLT" → retOf st'.data = Host.addrOf (k + 14) → rspOf st'.data = rspOf x.m0 - 2080#64 → reg st'.data .rdi = addrOf workerIdTlsIndexLabel →
      SameOutside x.m0.dmem st'.data.dmem (scratch x.m0 x.S) → Kept x.m0.dmem st'.data.dmem → st'.data.df = false → reg st'.data .rbx = view → reg st'.data .r14 = reg x.m0 .rsi →
      reg st'.data .r15 = data → (∀ r ∈ [Reg64.r12, .r13, .rbp], reg st'.data r = reg x.m0 r) → Saves x st'.data → FW x st'.data 16 (reg x.m0 .rdx) → Eventually tr R st') : Eventually tr R st := by
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 2080#64, 2088), (data, 16)]
  have hr : Rgs x ep0 bs := by
    refine ⟨by rw [hf]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    all_goals have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
    · interval_cases i
      cases hb
      exact oD
    all_goals exact absurd (show i ∈ [1] by simp; omega) hro
  have hk : Kept x.m0.dmem st.data.dmem := by rw [hst]; exact Kept.refl _
  have hwf := hr.wf hg hk
  have s0 : PSt ep0 bs k 0 st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start hg hk hpc ⟨rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    simp only [ep0, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [hst]
    exact ⟨(show rspOf x.m0 = rspOf x.m0 - 2080#64 + 2080#64 by rw [BitVec.sub_add_cancel]), hdi.trans (BitVec.add_zero _).symm⟩
  let env : Env := { ep0.env bs st.data with ret := (Host.addrOf (k + 14)).toBitVec }
  have hwf' : env.WFRo := ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩
  refine walk_thenR (env := env) (fun s P h ↦ .single (hlift s P h)) hpl w0 hwf' ⟨rfl, trivial⟩ (fun r a n hb i hi ↦ ((hr.inB hg) r a n hb i hi).1) (fun r a n hb hro i hi ↦ ((hr.inB hg) r a n hb i hi).2 hro) hpc
    (Match.ret s0.m (by decide)) ⟨fun s1 ⟨hm, _, hp1, hp2⟩ ↦ ?_, trivial⟩
  have rg : ∀ r, env.regs r = reg x.m0 r := fun r ↦ by show st.data.regs.get64 r = _; rw [hst]
  have fw : ∀ {o s}, symAt w0.S0 (.mem 0 o) = some s → rdF x s1.data (.mem 0 o) = s.eval env := fun hs ↦ by
    have := word_match hwf' hm (r := 0) (n := 2088) rfl hs
    show word _ (rspOf x.m0 - BitVec.ofNat 64 x.fsz + _) = _
    rw [hf]
    exact this
  refine cont s1 hp1 hp2 ((hm.regs .rsp _ rfl).trans (BitVec.add_zero _)) (hm.regs .rdi _ rfl) ?_ (fun a ha ↦ (hm.kept_ro hwf') a (hk a ha)) (hm.df.trans (by show st.data.df = _; rw [hst]; exact hg.df)) ?_ ((hm.regs .r14 _ rfl).trans (rg _))
    ((hm.regs .r15 _ rfl).trans (BitVec.add_zero _)) ?_ ⟨fun q hq ↦ (fw (w0_places.1 q hq)).trans (rg _), (fw w0_places.2.1).trans ?_⟩ ((fw w0_places.2.2).trans (rg _))
  · have hs := hm.sameOutside_within hwf' (lim := ep0.lim) (by decide)
    have hs' : SameOutside x.m0.dmem s1.data.dmem (InLim env ep0.lim) := by
      have : env.mem0 = x.m0.dmem := by show st.data.dmem = _; rw [hst]
      rw [← this]; exact hs
    refine hs'.mono fun a ⟨q, hq, b, n, hb, h1, h2⟩ ↦ ?_
    have h3 := hg.rsp; have h4 := hg.room
    have e : (rspOf x.m0 - 2080#64).toNat = (rspOf x.m0).toNat - 2080 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
    have : q.1 = 0 ∧ q.2.2 ≤ 2080 := by
      have : ∀ q ∈ ep0.lim, q.1 = 0 ∧ q.2.2 ≤ 2080 := by decide
      exact this q hq
    rw [this.1] at hb
    cases hb
    exact (hg.scr a).2 (by omega)
  · refine (hm.regs .rbx _ rfl).trans ?_
    have := rd_load (p := ep0) (bs := bs) (d := st.data) hwf (r := 1) (n := 16) rfl oD (fun q _ ↦ by rw [hst]) d0 (by decide)
    exact this
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hm.regs .r12 _ rfl).trans (rg _)
    · exact (hm.regs .r13 _ rfl).trans (rg _)
    · exact (hm.regs .rbp _ rfl).trans (rg _)
  · show env.load 0 2080 8 = _
    have hl := load_word (env := env) hwf' (r := 0) (o := 2080) (n := 2088) rfl (by decide)
    rw [hl]
    show word st.data.dmem (rspOf x.m0 - 2080#64 + 2080#64) = _
    rw [hst, BitVec.sub_add_cancel]

end

end ProverAsm.Bus.X64.Table.Fold
