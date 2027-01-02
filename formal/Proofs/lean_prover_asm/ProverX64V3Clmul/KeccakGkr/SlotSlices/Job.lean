module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Go
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `slot_slices`' dispatch: the claims of the job, and what they share

`JobIn`: what the dispatch's start gives of the job's memory. `slices_run`: each claim's walk is `ClaimRunSlots` for the slots `slotK`, whose
state after the worker's claims `ks` is `accOf δ ks`: no vector before the first claim, then the exclusive or of what the tasks of `ks` add.
`slices_use`: the claims share nothing but their worker's slot (`SlotUse`). `ClaimRunSlots.dispatch` takes both. The effect `δ` of the tasks
is a parameter: `TaskOk` for each claim is the open part.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

@[expose] public section

/-- Worker `w`'s slot, in the array at `arr`. -/
def slotOf (arr : BitVec 64) (w : Nat) : BitVec 64 := arr + BitVec.ofNat 64 (128 * w)

/-- The vector after the claims `ks`: the exclusive or of what their tasks add. -/
def accOf (δ : Nat → Nat → UInt8) (ks : List Claim) : Nat → UInt8 :=
  ks.foldl (fun a c ↦ runs δ (c.stop - c.start) c.start a) fun _ ↦ 0

/-- **The slots**: each worker's 24 bytes, no block before its first claim and then the vector's. -/
def slotK (arr : BitVec 64) (n : Nat) (δ : Nat → Nat → UInt8) : Slots where
  V w q := InRange (slotOf arr w) 24 q
  H w d := if wordOf d (slotOf arr w + BitVec.ofNat 64 0) 8 = 2 ^ 64 - 1 then []
    else [(BitVec.ofNat 64 (wordOf d (slotOf arr w + BitVec.ofNat 64 8) 8), 3072 * n)]
  I w ks d := ks = [] ∧ WordAt d (slotOf arr w + BitVec.ofNat 64 0) 8 (2 ^ 64 - 1) ∨ ks ≠ [] ∧ ∃ p, SlotVec (slotOf arr w) n d p (accOf δ ks)

/-- **The job's memory at the dispatch's start** `e`, and where it lies: `J` the job's bytes, `R` those that a claim reads, `x` the job's data in
`Ctx` (its fields of one claim are not used). -/
structure JobIn [Host] (k : Nat) (x : Ctx) (tbs : Nat → BitVec 64) (ids : Prop) (job : Job) (J : BitVec 64 → Prop) (e : DataMem) : Prop where
  data : job.data = x.data
  entry : job.entry = Host.addrOf (k + 0)
  tasks : job.tasks < 2 ^ 64
  ids : ids
  room : 5376 + 8 + x.S' ≤ x.S
  budget : x.rt.budget ≤ x.S'
  words : ∀ p ∈ x.ws, WordAt e (p.1 + BitVec.ofNat 64 p.2.1) 8 p.2.2
  obj : ∀ r ∈ x.objs, NoWrap r.1 r.2 ∧ ∀ i < r.2, x.R (r.1 + BitVec.ofNat 64 i)
  idx : NoWrap (addrOf workerIdTlsIndexLabel) 16 ∧ (∀ q, InRange (addrOf workerIdTlsIndexLabel) 16 q → x.R q) ∧
    WordAt e (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  lit : ∀ l ∈ lits, WordAt e (addrOf l.1) 8 l.2.toNat ∧ NoWrap (addrOf l.1) 8 ∧ ∀ i < 8, x.R (addrOf l.1 + BitVec.ofNat 64 i)
  read : ∀ q, x.R q → J q ∧ ∀ w < x.T, ¬ InRange (slotOf x.arr w) 24 q
  slot : ∀ w < x.T, ∀ q, InRange (slotOf x.arr w) 24 q → J q ∧ ¬ HeapGot q
  arr : x.arr.toNat + 128 * x.T ≤ 2 ^ 64
  init : ∀ w < x.T, WordAt e (slotOf x.arr w + BitVec.ofNat 64 0) 8 (2 ^ 64 - 1)
  pos : 0 < x.slots
  small : x.slots < 3002399751580331

/-- The bytes that a claim writes: its worker's slot. -/
def slotW (x : Ctx) (c : Claim) (q : BitVec 64) : Prop := InRange (slotOf x.arr c.worker) 24 q

/-- **The claim `c` entered at `m`**, as a `Ctx`. -/
def Ctx.at [Kraken.Labels] (x : Ctx) (tbs : Nat → BitVec 64) (ids : Prop) (δ : Nat → Nat → UInt8) (c : Claim) (m : MachineData) : Ctx :=
  { x with
    m0 := m
    tb := tbs c.worker
    w := c.worker
    start := c.start
    stop := c.stop
    R := RdNum ids (tbs c.worker) x.R
    W := (slotK x.arr x.slots δ).Wr (slotW x) m c }

end

public section

theorem runs_congr (δ : Nat → Nat → UInt8) {i : Nat} : ∀ (n t : Nat) {a b : Nat → UInt8}, a i = b i → runs δ n t a i = runs δ n t b i
  | 0, _, _, _, h => h
  | n + 1, t, _, _, h => runs_congr δ n (t + 1) (by simp only [h])

theorem SlotVec.H {arr : BitVec 64} {n w : Nat} {δ : Nat → Nat → UInt8} {d : DataMem} {p : BitVec 64} {a : Nat → UInt8} (hn : n < 2 ^ 64 - 1)
    (h : SlotVec (slotOf arr w) n d p a) : (slotK arr n δ).H w d = [(p, 3072 * n)] := by
  show (if wordOf d (slotOf arr w + BitVec.ofNat 64 0) 8 = 2 ^ 64 - 1 then _ else _) = _
  rw [h.cap.2, ite_eq_right (by omega), h.ptr.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem slotNone_H {arr : BitVec 64} {n w : Nat} {δ : Nat → Nat → UInt8} {d : DataMem} (h : WordAt d (slotOf arr w + BitVec.ofNat 64 0) 8 (2 ^ 64 - 1)) :
    (slotK arr n δ).H w d = [] := ite_eq_left h.2

/-- A slot's blocks are read from its bytes. -/
theorem slot_blocks {arr : BitVec 64} {n w : Nat} {δ : Nat → Nat → UInt8} {d d' : DataMem} (h : ∀ q, InRange (slotOf arr w) 24 q → d'.get? q = d.get? q) :
    (slotK arr n δ).H w d' = (slotK arr n δ).H w d := by
  have e : ∀ o, o + 8 ≤ 24 → wordOf d' (slotOf arr w + BitVec.ofNat 64 o) 8 = wordOf d (slotOf arr w + BitVec.ofNat 64 o) 8 := fun o ho ↦
    wordOf_congr fun i hi ↦ h _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_ofNat (by omega) (by decide))
  show (if _ then _ else _) = (if _ then _ else _)
  rw [e 0 (by decide), e 8 (by decide)]

theorem slotOf_toNat {x : Ctx} (ha : x.arr.toNat + 128 * x.T ≤ 2 ^ 64) {w : Nat} (hw : w < x.T) :
    (slotOf x.arr w).toNat = x.arr.toNat + 128 * w ∧ NoWrap (slotOf x.arr w) 24 := by
  have e : (slotOf x.arr w).toNat = x.arr.toNat + 128 * w := Sym.toNat_add_ofNat _ _ (by omega)
  exact ⟨e, by unfold NoWrap; omega⟩

theorem slot_mine {x : Ctx} (ha : x.arr.toNat + 128 * x.T ≤ 2 ^ 64) {w w' : Nat} (hw : w < x.T) (hw' : w' < x.T) {q : BitVec 64}
    (h : InRange (slotOf x.arr w) 24 q) (h' : InRange (slotOf x.arr w') 24 q) : w = w' := by
  obtain ⟨e, n⟩ := slotOf_toNat ha hw
  obtain ⟨e', n'⟩ := slotOf_toNat ha hw'
  have h1 := (Sym.inRange_iff n).1 h
  have h2 := (Sym.inRange_iff n').1 h'
  omega

section
variable [Host] {k : Nat} {x : Ctx} {tbs : Nat → BitVec 64} {ids : Prop} {job : Job} {J : BitVec 64 → Prop} {e : DataMem} {δ : Nat → Nat → UInt8}

/-- **What the claims share is their worker's slot.** -/
theorem slices_use (hj : JobIn k x tbs ids job J e) :
    SlotUse x.T job.tasks J (slotK x.arr x.slots δ) (fun _ ↦ x.R) (slotW x) (fun _ _ _ ↦ True) e where
  apart c c' hc hc' _ q hW h := by
    rcases h with h | h
    · exact ⟨slot_mine hj.arr hc.2.2 hc'.2.2 hW h, hW⟩
    · exact absurd hW ((hj.read q h).2 _ hc.2.2)
  mine c w q hc hw h h' := slot_mine hj.arr hc.2.2 hw h h'
  sub _ _ _ h := h
  slot w q hw h := (hj.slot w hw q h).1
  frame _ _ _ _ _ _ _ := trivial
  blocks _ _ _ h := slot_blocks fun q hq ↦ h q (.inl hq)
  stay := Slots.stays fun _ _ _ ↦ slot_blocks
  keep w ks d d' h ha := by
    have hV : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (slotOf x.arr w + BitVec.ofNat 64 o) 8 v → WordAt d' (slotOf x.arr w + BitVec.ofNat 64 o) 8 v :=
      fun ho hw ↦ hw.of_agree fun i hi ↦ ha _ (.inl (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_ofNat (by omega) (by decide)))
    rcases h with ⟨h1, h2⟩ | ⟨h1, p, h2⟩
    · exact .inl ⟨h1, hV (by decide) h2⟩
    · have hH := h2.H (δ := δ) (by have := hj.small; omega)
      exact .inr ⟨h1, p, hV (by decide) h2.cap, hV (by decide) h2.ptr, hV (by decide) h2.len, fun i hi ↦ (ha _ (.inr (by
        rw [hH]; exact ⟨_, List.mem_singleton.2 rfl, inRange_ofNat hi (by have := hj.small; omega)⟩))).trans (h2.bytes i hi)⟩
  init w hw := ⟨slotNone_H (hj.init w hw), .inl ⟨rfl, hj.init w hw⟩⟩

/-- **The claim's entry**, from the job's memory. -/
theorem JobIn.ok (hj : JobIn k x tbs ids job J e) {c : Claim} (hc : ClaimOf x.T job.tasks c) {m : MachineData} {cell : BitVec 64}
    (hp : ClaimPre x.S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m) (hg : GotSeen m x.S) (hn : NumSeen x.S J (tbs c.worker) c.worker m)
    (hJ : ∀ q, J q → (m.dmem.get? q).isSome) (he : ∀ q, (x.R q ∨ slotW x c q) ∧ ¬ InRange (slotOf x.arr c.worker) 24 q → m.dmem.get? q = e.get? q)
    (hh : HeldOk x.S (RdNum ids (tbs c.worker) x.R) (slotW x c) m ((slotK x.arr x.slots δ).H c.worker m.dmem)) :
    (x.at tbs ids δ c m).Ok := by
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -, p10⟩ := hp
  have hR : ∀ q, x.R q → m.dmem.get? q = e.get? q := fun q hq ↦ he q ⟨.inl hq, (hj.read q hq).2 _ hc.2.2⟩
  have hw : ∀ {a : BitVec 64} {v : Nat}, WordAt e a 8 v → (∀ i < 8, x.R (a + BitVec.ofNat 64 i)) → WordAt m.dmem a 8 v :=
    fun h h' ↦ h.of_agree fun i hi ↦ hR _ (h' i hi)
  have hWr : ∀ q, (x.at tbs ids δ c m).W q → ¬ scratchRet m x.S q ∧ ¬ (RdNum ids (tbs c.worker) x.R q ∨ HeapGot q) := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hq⟩
    · obtain ⟨h1, h2⟩ := hj.slot _ hc.2.2 q hq
      refine ⟨fun hs ↦ p6 q hs h1, fun h ↦ ?_⟩
      rcases h with (h | ⟨-, h⟩) | h
      · exact (hj.read q h).2 _ hc.2.2 hq
      · exact hn.job q h h1
      · exact h2 h
    · have := (hh.each b hb).2.2.2.2.2 q hq
      exact ⟨fun h ↦ this (.inr (.inr (.inl h))), fun h ↦ this (h.elim .inl fun h ↦ .inr (.inr (.inr (.inl h))))⟩
  have hfix : ∀ q, RdNum ids (tbs c.worker) x.R q ∨ HeapGot q → scratchRet m x.S q → False := fun q hq hs ↦ by
    rcases hq with (h | ⟨-, h⟩) | ⟨l, hl, -, h⟩
    · exact p6 q hs (hj.read q h).1
    · exact hn.stack q h hs
    · have := (hg.2 q hs) l hl
      obtain ⟨h1, h2⟩ := (Sym.inRange_iff (hg.1 l hl).2).1 h
      obtain ⟨i, hi, rfl⟩ := Cfg.addr_of_range h1 h2
      exact this i hi (by have := inRange_ofNat (a := gotAddr l + BitVec.ofNat 64 i) (i := 0) (n := 1) (by decide) (by decide); rwa [show gotAddr l + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = gotAddr l + BitVec.ofNat 64 i from BitVec.add_zero _] at this)
  exact {
    stack := p4
    room := hj.room
    budget := hj.budget
    df := .of p5 p10
    rdi := p1.trans hj.data
    rsi := p2
    rdx := p3
    lt := hc.1
    words := fun p hp ↦ hw (hj.words p hp) fun i hi ↦ by
      have : ∃ r ∈ x.objs, p.1 = r.1 ∧ p.2.1 + 8 ≤ r.2 := by
        have hp' : p ∈ x.ws := hp
        simp only [Ctx.ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨(x.data, 16), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
        · exact ⟨(x.data, 16), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
        · exact ⟨(x.sv, 24), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
        · exact ⟨(x.sv, 24), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
        · exact ⟨(x.sv, 24), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
        · exact ⟨(x.cl, 24), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
        · exact ⟨(x.cl, 24), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
        · exact ⟨(x.p1, 8), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
        · exact ⟨(x.p2, 8), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
        · exact ⟨(x.p3, 8), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
        · exact ⟨(x.c2, 8), by simp [Ctx.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      obtain ⟨r, hr, e1, e2⟩ := this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, e1]
      exact (hj.obj r hr).2 _ (by omega)
    obj := fun r hr ↦ ⟨fun i hi ↦ hJ _ (hj.read _ ((hj.obj r hr).2 i hi)).1, (hj.obj r hr).1, fun i hi ↦ .inl ((hj.obj r hr).2 i hi)⟩
    idx := ⟨hj.idx.1, fun q hq ↦ .inl (hj.idx.2.1 q hq), hw hj.idx.2.2 fun i hi ↦ hj.idx.2.1 _ (by
      rw [show addrOf workerIdTlsIndexLabel + 8#64 + BitVec.ofNat 64 i = addrOf workerIdTlsIndexLabel + BitVec.ofNat 64 (8 + i) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact inRange_ofNat (by omega) (by decide))⟩
    num := ⟨hn.word, hn.noWrap, fun i hi ↦ .inr ⟨hj.ids, inRange_ofNat hi (by decide)⟩⟩
    lit := fun l hl ↦ ⟨hw (hj.lit l hl).1 (hj.lit l hl).2.2, (hj.lit l hl).2.1, fun i hi ↦ .inl ((hj.lit l hl).2.2 i hi)⟩
    got := hg
    fix := fun q hq ↦ ⟨hfix q hq, fun h ↦ (hWr q h).2 hq⟩
    wstk := fun q hq ↦ (hWr q hq).1
    slot := ⟨fun i hi ↦ hJ _ (hj.slot _ hc.2.2 _ (inRange_ofNat hi (by decide))).1, (slotOf_toNat hj.arr hc.2.2).2, fun i hi ↦ .inl (inRange_ofNat hi (by decide))⟩
    pos := hj.pos
    small := hj.small
    worker := hc.2.2 }

/-- **Each claim's confined walk**, with at most two segment ends before its last segment, given the effect of a task (`task`). -/
theorem slices_run (hp : Placed code k) (hst : ∀ s, ClaimNull (sliceCalls k) s → x.stp s) {cell : BitVec 64} (hj : JobIn k x tbs ids job J e)
    (task : ∀ c m, ClaimOf x.T job.tasks c → (x.at tbs ids δ c m).Ok → (∀ q, x.R q → m.dmem.get? q = e.get? q) → TaskOk (x.at tbs ids δ c m) k δ) :
    ClaimRunSlots x.rt x.S x.T tbs ids job cell J (slotK x.arr x.slots δ) (fun _ ↦ x.R) (slotW x) (fun _ _ _ ↦ True) (fun _ ↦ 2) x.stp e := by
  intro c hc m ks hpre hg hn hJ _ he hI hh
  have hx := hj.ok hc hpre hg (hn hj.ids) hJ he hh
  have hsm := hj.small
  have hslot : SlotIn (x.at tbs ids δ c m) := by
    rcases hI with ⟨-, h⟩ | ⟨-, p, h⟩
    · exact .inl h
    · refine .inr ⟨p, _, h, ?_⟩
      have hH := h.H (δ := δ) (by omega)
      have he := hh.each (p, 3072 * x.slots) (by rw [hH]; exact List.mem_singleton.2 rfl)
      refine ⟨he.2.2.2.1, fun i hi ↦ ?_⟩
      have hin : InRange p (3072 * x.slots) (p + BitVec.ofNat 64 i) := inRange_ofNat hi (by omega)
      have hw : (x.at tbs ids δ c m).W (p + BitVec.ofNat 64 i) := .inr ⟨(p, 3072 * x.slots), by rw [hH]; exact List.mem_singleton.2 rfl, hin⟩
      have ho := he.2.2.2.2.2 _ hin
      exact ⟨.inr (.inl hw), .inl hw, fun hf ↦ (hx.fix _ hf).2 hw, hx.wstk _ hw, fun hs ↦ ho (.inr (.inl hs))⟩
  rw [hj.entry]
  refine claim_go hx hp hst (task c m hc hx fun q hq ↦ he q ⟨.inl hq, (hj.read q hq).2 _ hc.2.2⟩) (Nat.lt_of_le_of_lt hc.2.1 hj.tasks) hslot
    (fun bs d hd ↦ ?_) fun bs p a st hf hd ↦ ?_
  · have : (slotK x.arr x.slots δ).H c.worker d = (slotK x.arr x.slots δ).H c.worker m.dmem := slot_blocks hd
    exact ⟨fun b hb ↦ by rw [this]; exact hb, fun b hb ↦ .inl (by rwa [this] at hb)⟩
  · have hH : (slotK x.arr x.slots δ).H c.worker st.data.dmem = [(p, 3072 * x.slots)] := SlotVec.H (by omega) hd.slot
    have hv : ∀ ks', (slotK x.arr x.slots δ).I c.worker ks' m.dmem → SlotVec (slotOf x.arr c.worker) x.slots st.data.dmem p (accOf δ (ks' ++ [c])) := fun ks' hI' ↦ by
      refine ⟨hd.slot.cap, hd.slot.ptr, hd.slot.len, fun i hi ↦ (hd.slot.bytes i hi).trans (congrArg some ?_)⟩
      rw [accOf, List.foldl_append]
      refine runs_congr δ _ _ ?_
      rcases hf with ⟨hs, -⟩ | ⟨hs, -, rfl⟩
      · rcases hI' with ⟨-, h⟩ | ⟨-, p', h⟩
        · have := h.2.symm.trans hs.cap.2
          have e' : (x.at tbs ids δ c m).slots = x.slots := rfl
          omega
        · have hp' : p' = p := BitVec.eq_of_toNat_eq (h.ptr.2.symm.trans hs.ptr.2)
          subst hp'
          exact Option.some.inj ((hs.bytes i hi).symm.trans (h.bytes i hi))
      · rcases hI' with ⟨rfl, -⟩ | ⟨-, p', h⟩
        · rfl
        · have := h.cap.2.symm.trans hs.2
          omega
    refine ⟨hd.pc, hd.rsp, hd.regs, hd.df, ⟨trivial, fun b hb ↦ ?_, fun ks' hI' ↦ .inr ⟨by simp, p, hv ks' hI'⟩⟩, fun b hb ↦ ?_⟩
    · rw [show (slotK x.arr x.slots δ).H c.worker st.data.dmem = [(p, 3072 * x.slots)] from hH] at hb
      rcases hf with ⟨hs, -⟩ | ⟨-, rfl, -⟩
      · exact .inl (by rw [show (slotK x.arr x.slots δ).H c.worker m.dmem = [(p, 3072 * x.slots)] from SlotVec.H (by omega) hs]; exact hb)
      · exact .inr hb
    · rw [show (slotK x.arr x.slots δ).H c.worker st.data.dmem = [(p, 3072 * x.slots)] from hH]
      rcases hf with ⟨hs, -⟩ | ⟨hs, -, -⟩
      · rwa [show (slotK x.arr x.slots δ).H c.worker m.dmem = [(p, 3072 * x.slots)] from SlotVec.H (by omega) hs] at hb
      · rw [show (slotK x.arr x.slots δ).H c.worker m.dmem = [] from slotNone_H hs] at hb; cases hb

end

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
