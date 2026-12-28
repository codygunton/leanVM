module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Ctx
public import ProverAsm.Runtime.LibcWitness.Pool
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Ctx
public meta import Bridge.ProverAsm.Statement.Runtime.Tls
import ProverAsm.Heavy

/-!
# `slot_slices`' claims: the walk, for any effect of a task

`TaskOk x δ`: from the head of the loop on the tasks, with the slot's vector at `p`, task `t` changes byte `i` of the vector by
`δ t i` (exclusive or), and nothing else of the claim's but its frame, or the run stops.

`claim_go`: with it the claim has its two segment ends (the call of `__tls_get_addr`; `malloc`, or none) and ends at its return with the
slot initialized and its vector `runs δ` of what it was: of zeros, if this claim allocated it.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

@[expose] public section

/-- A slot at `sl` that holds a vector at `p` of `n` groups of 64 sums of 48 bytes, the bytes `a`. -/
structure SlotVec (sl : BitVec 64) (n : Nat) (d : DataMem) (p : BitVec 64) (a : Nat → UInt8) : Prop where
  cap : WordAt d (sl + BitVec.ofNat 64 0) 8 n
  ptr : WordAt d (sl + BitVec.ofNat 64 8) 8 p.toNat
  len : WordAt d (sl + BitVec.ofNat 64 16) 8 n
  bytes : ∀ i < 3072 * n, d.get? (p + BitVec.ofNat 64 i) = some (a i)

/-- The claim's slot with such a vector. -/
abbrev SlotAt (x : Ctx) : DataMem → BitVec 64 → (Nat → UInt8) → Prop := SlotVec x.sl x.slots

/-- The vector's block: the claim's to write, off its other bytes. -/
structure Blk [Kraken.Labels] (x : Ctx) (p : BitVec 64) (bs : List (BitVec 64 × Nat)) : Prop where
  noWrap : NoWrap p x.len
  off : ∀ i < x.len, x.rd bs (p + BitVec.ofNat 64 i) ∧ x.wr bs (p + BitVec.ofNat 64 i) ∧ ¬ x.Fix (p + BitVec.ofNat 64 i) ∧
    ¬ scratchRet x.m0 x.S (p + BitVec.ofNat 64 i) ∧ ¬ InRange x.sl 24 (p + BitVec.ofNat 64 i)

/-- The body at directive `i`. -/
structure Body [Host] (x : Ctx) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = x.B + 8#64
  df : st.data.df = false
  mem : Mem x st.data.dmem

/-- The masks' words in the frame: 3 vectors of 4 equal words. -/
def masks : List (Nat × Nat) := [(56, 225176545447116), (88, 47851476196393130), (120, 4042322160)]

/-- **The head of the loop on the tasks** (`i = 48`), or its test (`i = 497`), with `t` the next task. -/
structure AtLoop [Host] (x : Ctx) (k i : Nat) (p : BitVec 64) (t : Nat) (a : Nat → UInt8) (st : MachineState) : Prop extends Body x k i st where
  r14 : reg st.data .r14 = BitVec.ofNat 64 t
  r15 : reg st.data .r15 = x.B + BitVec.ofNat 64 3312
  slots : WordAt st.data.dmem (x.B + BitVec.ofNat 64 16) 8 x.slots
  ptr : WordAt st.data.dmem (x.B + BitVec.ofNat 64 32) 8 p.toNat
  c2 : WordAt st.data.dmem (x.B + BitVec.ofNat 64 40) 8 x.c2.toNat
  mask : ∀ q ∈ masks, ∀ j < 4, WordAt st.data.dmem (x.B + BitVec.ofNat 64 (q.1 + 8 * j)) 8 q.2
  slot : SlotAt x st.data.dmem p a

/-- **Task `t` changes the vector by `δ t`.** -/
def TaskOk [Host] (x : Ctx) (k : Nat) (δ : Nat → Nat → UInt8) : Prop :=
  ∀ bs p t a st, Blk x p bs → t < x.stop → AtLoop x k 48 p t a st →
    Eventually (x.tr bs) (fun st1 ↦ x.stp st1 ∨ x.Ran bs st.data.dmem st1.data.dmem ∧
      AtLoop x k 497 p (t + 1) (fun i ↦ a i ^^^ δ t i) st1) st

/-- The vector `a` after `n` tasks from `t`. -/
def runs (δ : Nat → Nat → UInt8) : Nat → Nat → (Nat → UInt8) → Nat → UInt8
  | 0, _, a => a
  | n + 1, t, a => runs δ n (t + 1) fun i ↦ a i ^^^ δ t i

/-- **The claim's return.** -/
structure Done [Kraken.Labels] (x : Ctx) (p : BitVec 64) (a : Nat → UInt8) (st : MachineState) : Prop where
  pc : st.pc = retOf x.m0
  rsp : rspOf st.data = rspOf x.m0 + 8#64
  regs : ∀ g, calleeSaved g = true → st.data.regs.get64 g = x.m0.regs.get64 g
  df : st.data.df = false
  slot : SlotAt x st.data.dmem p a

def retS : SState := frS
def loopS : SState := initRo [1, 2, 3, 4] [5384, 24, 8, 8, 8] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)] [(".LCPI256_8", 2), (".LCPI256_9", 3), (".LCPI256_10", 4)]
def fillS : SState := init [5384, 24] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]
def gotS (l : Label) : SState := initRo [1] [5384, 8] [(.rsp, .ptr 0 8)] [(l, 1)]
def headS : SState := initRo [1] [5384, 16] [(.rsp, .ptr 0 5376), (.rdi, .ptr 1 0)]
def slotTerm : Sym := .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 0 8) (.load 1 8 8)) (.lit 7))
def slotS : SState := initRo [1, 2, 3, 4, 5] [5384, 24, 8, 24, 24, 16] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rbx, .ptr 5 0)] [] []
  [(.bin .add .W64 (.reg .rax) (.label workerIdDtpoffLabel), 2, 0), (.load 5 8 8, 4, 0), (slotTerm, 3, 0)]
def newS : SState := initRo [1, 2, 3, 4] [5384, 24, 8, 8, 8] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)] [] []
  [(.load 1 8 8, 2, 0), (.load 2 0 8, 3, 0), (.load 3 0 8, 4, 0)]

def cutsE : List Nat := [35, 48, 499, 509, 532, 546, 549, 553, 600, 605]

end

sym_walk w497 := run code jt cutsE 497 frS
sym_walk w499 := run code [] [] 499 frS

public section

variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

/-- The frame alone as a walk's regions. -/
theorem Body.frame {i : Nat} {st : MachineState} (h : Body x k i st) : Regs x bs st.data.dmem [] [] :=
  .of_ro h.mem.fr (fun _ h ↦ absurd h List.not_mem_nil) rfl

theorem Body.frMatch {i : Nat} {st : MachineState} (h : Body x k i st) {ret : BitVec 64} : Match (x.env st.data [] [] ret) frS st.data :=
  match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨frame_known h.rsp, trivial⟩ trivial trivial trivial

omit [Host] in
/-- The vector's bytes and the slot's words are where the claim keeps no other byte. -/
theorem SlotAt.agree {d d' : DataMem} {p : BitVec 64} {a : Nat → UInt8} (h : SlotAt x d p a)
    (hs : ∀ q, InRange x.sl 24 q → d'.get? q = d.get? q) (hb : ∀ i < x.len, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    SlotAt x d' p a := by
  have w : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (x.sl + BitVec.ofNat 64 o) 8 v → WordAt d' (x.sl + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hw.of_agree fun i hi ↦ hs _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_ofNat (by omega) (by decide))
  exact ⟨w (by decide) h.cap, w (by decide) h.ptr, w (by decide) h.len, fun i hi ↦ (hb i hi).trans (h.bytes i hi)⟩

theorem Ctx.Ok.slot_off (hx : x.Ok) {q : BitVec 64} (h : InRange x.sl 24 q) : x.W q ∧ ¬ scratchRet x.m0 x.S q ∧ ¬ x.Fix q := by
  obtain ⟨-, h2, h3⟩ := hx.slot
  have e := (Sym.inRange_iff h2).1 h
  obtain ⟨i, hi, rfl⟩ := addr_of_range e.1 e.2
  exact ⟨h3 i hi, hx.wstk _ (h3 i hi), fun hf ↦ (hx.fix _ hf).2 (h3 i hi)⟩

/-- A walk that writes only the frame keeps the slot and its vector. -/
theorem SlotAt.walk (hx : x.Ok) {p : BitVec 64} (hb : Blk x p bs) {a : Nat → UInt8} {m m' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {ret : BitVec 64} (hr : Regs x bs m.dmem rs ro) {S : SState} (hm : Match (x.env m rs ro ret) S m')
    (hl : writesWithin S [(0, 0, 5384)] = true) (h : SlotAt x m.dmem p a) : SlotAt x m'.dmem p a :=
  h.agree (fun _ hq ↦ hr.same_off hx hm hl (hx.slot_off hq).2.1) fun i hi ↦ hr.same_off hx hm hl (hb.off i hi).2.2.2.1

/-! ## The loop on the tasks -/

/-- The return address, as the walk of the epilogue loads it. -/
theorem load_ret (hx : x.Ok) {d : DataMem} (h : Mem x d) {env : Env} (hb : env.base 0 = x.B) (hm : env.mem0 = d) :
    Int64.ofBitVec (env.load 0 5376 8) = retOf x.m0 := by
  obtain ⟨e, h1, h2, h3⟩ := hx.B_toNat
  have ea : x.B + BitVec.ofNat 64 5376 = rspOf x.m0 := by unfold Ctx.B; exact BitVec.sub_add_cancel _ _
  have hm0 : Mapped x.m0.dmem (rspOf x.m0) 8 := fun i hi ↦ by
    rw [← ea, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hx.stk0 (hx.fr_stk (hx.fr_at (i := 5376 + i) (by omega)).2)
  have hw : WordAt x.m0.dmem (rspOf x.m0) 8 (word x.m0.dmem (rspOf x.m0)).toNat := LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    rw [List.getElem_map, List.getElem_range]; exact Sym.get?_of_word hm0 (by simpa using hi)
  rw [ldW hb (v := word x.m0.dmem (rspOf x.m0)) (by
    rw [hm, ea]
    exact hw.of_agree fun i hi ↦ by rw [← ea, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.ret i hi)]
  rfl

omit [Host] in
theorem saved_mem : ∀ g, calleeSaved g = true → ∃ p ∈ savedW, p.2 = g := by
  intro g hg
  cases g <;> revert hg <;> decide

/-- The registers that the epilogue loads. -/
theorem epi_regs {d d' : MachineData} (h : Mem x d.dmem) {S : SState} (hm : Match (x.env d [] [] 0) S d')
    (hS : ∀ p ∈ savedW, S.reg p.2 = some (.load 0 p.1 8)) (g : Reg64) (hg : calleeSaved g = true) : d'.regs.get64 g = x.m0.regs.get64 g := by
  obtain ⟨p, hp, rfl⟩ := saved_mem g hg
  exact (hm.regs p.2 _ (hS p hp)).trans (ldW rfl (h.top _ hp))

theorem epi_rsp {d d' : MachineData} {S : SState} (hm : Match (x.env d [] [] 0) S d') (hS : S.reg .rsp = some (.ptr 0 5384)) :
    rspOf d' = rspOf x.m0 + 8#64 := by
  refine (hm.regs .rsp _ hS).trans ?_
  have e : (Sym.ptr 0 5384).eval (x.env d [] [] 0) = rspOf x.m0 - BitVec.ofNat 64 5376 + (BitVec.ofNat 64 5376 + 8#64) := rfl
  rw [e, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **The epilogue.** -/
theorem epilogue (hx : x.Ok) (hp : Placed code k) {p : BitVec 64} (hb : Blk x p bs) {a : Nat → UInt8} {st : MachineState} (h : Body x k 499 st)
    (hs : SlotAt x st.data.dmem p a) : Eventually (x.tr bs) (fun st1 ↦ x.Ran bs st.data.dmem st1.data.dmem ∧ Done x p a st1) st := by
  have hr := h.frame (bs := bs)
  refine hr.walk hx hp w499 (ret := 0) h.pc h.frMatch ⟨trivial, trivial⟩ ⟨fun st1 ⟨h1, _, h3⟩ ↦ .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
  · exact hr.ran hx h1 (lim := []) (by decide +kernel) rfl
  · exact h3.trans (load_ret hx h.mem rfl rfl)
  · exact epi_rsp h1 (by decide +kernel)
  · exact epi_regs h.mem h1 (by decide +kernel)
  · exact h1.df.trans h.df
  · exact hs.walk hx hb hr h1 (by decide +kernel)

/-- What a segment from `st` shows: a stop, or `P` with only the claim's bytes written. -/
abbrev Seg (x : Ctx) (bs : List (BitVec 64 × Nat)) (P : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (x.tr bs) (fun st1 ↦ x.stp st1 ∨ x.Ran bs st.data.dmem st1.data.dmem ∧ P st1) st

/-- A run, then a segment. -/
theorem Seg.bind {P Q : MachineState → Prop} {st : MachineState} (h : Seg x bs P st) (hn : ∀ st1, P st1 → Seg x bs Q st1) : Seg x bs Q st :=
  eventually_trans _ _ _ _ h fun st1 h1 ↦ h1.elim (fun h ↦ .done _ (.inl h)) fun ⟨hr, h1⟩ ↦
    Eventually.monoR (hn st1 h1) fun _ h2 ↦ h2.imp_right fun ⟨hr', h2⟩ ↦ ⟨hr.trans hr', h2⟩

/-- **The loop on the tasks**, to the return. -/
theorem loop (hx : x.Ok) (hp : Placed code k) {δ : Nat → Nat → UInt8} (task : TaskOk x k δ) {p : BitVec 64} (hb : Blk x p bs)
    (hstop : x.stop < 2 ^ 64) : ∀ n t a st, t + (n + 1) = x.stop → AtLoop x k 48 p t a st → Seg x bs (Done x p (runs δ (n + 1) t a)) st := by
  intro n
  induction n with
  | zero =>
    intro t a st ht h
    refine Seg.bind (task bs p t a st hb (by omega) h) fun st1 h1 ↦ ?_
    have hr := h1.frame (bs := bs)
    have e14 : x.stop = t + 1 := by omega
    refine hr.walk hx hp w497 (ret := 0) h1.pc h1.frMatch ⟨trivial, trivial, trivial⟩ ⟨fun st2 ⟨m2, c2, _⟩ ↦ ?_, fun st2 ⟨m2, c2, p2⟩ ↦ ?_, trivial⟩
    · refine absurd c2.1 ?_
      have e1 : (Sym.reg .r14).eval (x.env st1.data [] [] 0) = BitVec.ofNat 64 (t + 1) := h1.r14
      have e2 : (Sym.load 0 24 8).eval (x.env st1.data [] [] 0) = BitVec.ofNat 64 (t + 1) := by rw [← e14]; exact ld rfl h1.mem.stop
      simp only [SBool.eval, e1, e2, CmpOp.apply]
      simp
    · have b2 : Body x k 499 st2 := ⟨p2, m2.regs .rsp (.ptr 0 8) rfl, m2.df.trans h1.df, hr.keep hx h1.mem m2 (lim := []) (by decide +kernel) rfl rfl⟩
      exact Eventually.monoR (epilogue hx hp hb b2 (h1.slot.walk hx hb hr m2 (by decide +kernel))) fun _ h ↦
        .inr ⟨(hr.ran hx m2 (lim := []) (by decide +kernel) rfl).trans h.1, h.2⟩
  | succ n ih =>
    intro t a st ht h
    refine Seg.bind (task bs p t a st hb (by omega) h) fun st1 h1 ↦ ?_
    have hr := h1.frame (bs := bs)
    refine hr.walk hx hp w497 (ret := 0) h1.pc h1.frMatch ⟨trivial, trivial, trivial⟩ ⟨fun st2 ⟨m2, c2, p2⟩ ↦ ?_, fun st2 ⟨m2, c2, _⟩ ↦ ?_, trivial⟩
    · have w : ∀ {o v : Nat}, o + 8 ≤ 5384 → WordAt st1.data.dmem (x.B + BitVec.ofNat 64 o) 8 v → WordAt st2.data.dmem (x.B + BitVec.ofNat 64 o) 8 v :=
        fun ho hw ↦ hr.word hx m2 (lim := []) (by decide +kernel) ho rfl hw
      have l2 : AtLoop x k 48 p (t + 1) (fun i ↦ a i ^^^ δ t i) st2 :=
        ⟨⟨p2, m2.regs .rsp (.ptr 0 8) rfl, m2.df.trans h1.df, hr.keep hx h1.mem m2 (lim := []) (by decide +kernel) rfl rfl⟩,
          (m2.regs .r14 (.reg .r14) rfl).trans h1.r14, (m2.regs .r15 (.reg .r15) rfl).trans h1.r15, w (by decide) h1.slots, w (by decide) h1.ptr,
          w (by decide) h1.c2, fun q hq j hj ↦ w (by have : q.1 ≤ 120 := by revert q; decide
                                                     omega) (h1.mask q hq j hj), h1.slot.walk hx hb hr m2 (by decide +kernel)⟩
      exact Eventually.monoR (ih (t + 1) _ st2 (by omega) l2) fun _ h ↦ h.imp_right fun h ↦ ⟨(hr.ran hx m2 (lim := []) (by decide +kernel) rfl).trans h.1, h.2⟩
    · exfalso
      have e1 : (Sym.reg .r14).eval (x.env st1.data [] [] 0) = BitVec.ofNat 64 (t + 1) := h1.r14
      have e2 : (Sym.load 0 24 8).eval (x.env st1.data [] [] 0) = BitVec.ofNat 64 x.stop := ld rfl h1.mem.stop
      have e := e1.symm.trans (Eq.trans (by simpa [SBool.eval, CmpOp.apply] using c2.1) e2)
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop, Nat.mod_eq_of_lt (by omega)] at this
      omega

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
