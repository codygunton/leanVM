module

public import ProverAsm.Bus.X64.Products.VMessage.Load.Flush
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.Walks

/-!
# `vertical::message`'s task: the block's test, stepped

`t_step`: from the block's test `bt` (group `j`, the message `msgAt j`, the slots `G`) to the block
current `bk` with the message `preM j`: the group's block the message's (`preM_same`), else `flush`
(`FlushSpec`) on the `Message` in the local area (`flush_pre`) and, at its return `fr` (`frP`), the
new block stored (`preM_new`). Or `flush` stops.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.ProductsInto (badd bshr beq64)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- At `flush`'s return: `Bs`, `LoopQ` and the accumulators of the message `M` (the flushed one),
the new block (ghost 46), the slots, the shift. -/
def frP [Kraken.Labels] (S : Nat) (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) (task : Nat)
    (m0 : MachineData) (j : Nat) (M : Vertical.Message) (G : Vertical.Group) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  LPm S values ones eq task m0 j M g d ∧ (g 46).toNat = j / 2 ^ shiftOf eq ∧ Slots G g ∧
    (g 32).toNat = shiftOf eq

end

public section

/-- `LoopQ` of a message at a new block. -/
theorem LoopQ.reblock {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {task : Nat}
    {m0 : MachineData} {j : Nat} {m : Vertical.Message} {g g' : Nat → BitVec 64}
    (hQ : LoopQ values ones eq task m0 j m g) (hl : ∀ i < 32, i ≠ 24 → g' i = g i)
    (hm : ∀ i < 12, g' (348 + i) = g (348 + i)) {b : Nat} (hb : (g' 24).toNat = b) :
    LoopQ values ones eq task m0 j { m with block := b } g' :=
  ⟨by rw [hl 23 (by decide) (by decide)]; exact hQ.e23, by rw [hl 25 (by decide) (by decide)]; exact hQ.e25,
    by rw [hl 26 (by decide) (by decide)]; exact hQ.e26, by rw [hl 27 (by decide) (by decide)]; exact hQ.e27,
    by rw [hl 28 (by decide) (by decide)]; exact hQ.e28, by rw [hl 31 (by decide) (by decide)]; exact hQ.e31,
    by rw [hl 29 (by decide) (by decide)]; exact hQ.grp, by rw [hl 30 (by decide) (by decide)]; exact hQ.r13, hQ.lo,
    hQ.hi, hb, fun i hi => by rw [hm i hi]; exact hQ.tot i hi⟩

theorem σFl_none {j : Nat} (h1 : j ≠ 32) (h2 : j ≠ 46) : σFl.lookup j = none :=
  lookup_none_of_ne fun q hq e => by
    simp only [σFl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp at e <;> omega

theorem σT_none {j : Nat} (h : j ≠ 32) : σT.lookup j = none :=
  lookup_none_of_ne fun q hq e => by
    simp only [σT, List.mem_singleton] at hq
    subst hq; simp at e; omega

theorem σR_none {j : Nat} (h : j ≠ 24) : σR.lookup j = none :=
  lookup_none_of_ne fun q hq e => by
    simp only [σR, List.mem_singleton] at hq
    subst hq; simp at e; omega

/-- An address of the `Message` in the local area. -/
theorem msg_addr (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 1792 + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (1792 + (x + y)) := by
  simp only [addr_add, Nat.add_assoc]

section
variable [Host] {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- **The `Message` in the local area** at `flush`'s call: the accumulators' sums, the totals and
the block of `m`, the `SplitEq`'s address, as `flush` reads them. -/
theorem msg_words {g : Nat → BitVec 64} {d : DataMem}
    (hb : ∀ q < 62, ∀ t < 8, d.get? (g 21 + BitVec.ofNat 64 (1792 + 8 * q + t)) = some (Sym.byteOf (g (msgG q)) t))
    {m : Vertical.Message} (hI : AccInv accFacts g (msgN m.sums))
    (hT : ∀ i (h : i < 12), g (348 + i) = lwk (i % 3) (m.total ⟨i / 3, by omega⟩)) (hB : (g 24).toNat = m.block)
    (hnw : (g 21).toNat + 1792 + 512 ≤ 2 ^ 64) :
    MessageAt lanes d (g 21 + BitVec.ofNat 64 1792) m ∧
      UsizeAt d (off (g 21 + BitVec.ofNat 64 1792) 488) (g 23).toNat := by
  have hb' : ∀ q < 62, ∀ (o : Nat) t, o = 8 * q + t → t < 8 →
      d.get? (g 21 + BitVec.ofNat 64 1792 + BitVec.ofNat 64 o) = some (Sym.byteOf (g (msgG q)) t) := by
    intro q hq o t ho ht
    rw [addr_add, ho, ← Nat.add_assoc]
    exact hb q hq t ht
  have mg : ∀ q < 60, msgG q = 300 + q := fun q hq => by simp only [msgG, hq, ite_true]
  refine ⟨⟨fun i => sum4_of_words (w := fun c q => g (300 + 12 * i.val + 4 * c.val + q.val)) (fun c q t ht => ?_)
    fun c => ?_, ⟨?_, fun i hi => ?_⟩, ?_⟩, ?_⟩
  · show d.get? (g 21 + BitVec.ofNat 64 1792 + BitVec.ofNat 64 (96 * i.val) +
      BitVec.ofNat 64 (32 * c.val + 8 * q.val + t)) = _
    rw [addr_add (g 21 + BitVec.ofNat 64 1792)]
    have := hb' (12 * i.val + 4 * c.val + q.val) (by omega) (96 * i.val + (32 * c.val + 8 * q.val + t)) t
      (by omega) ht
    rwa [mg (12 * i.val + 4 * c.val + q.val) (by omega),
      show 300 + (12 * i.val + 4 * c.val + q.val) = 300 + 12 * i.val + 4 * c.val + q.val by omega] at this
  · obtain ⟨j0, j1, j2, j3, e0, e1, e2, e3, hv⟩ := hI i.val i.isLt c.val c.isLt
    rw [accGhost _ i.isLt _ c.isLt _ (by decide), Option.some.injEq] at e0 e1 e2 e3
    subst e0 e1 e2 e3
    show Field.Lanes.red (g (300 + 12 * i.val + 4 * c.val + 0) ^^^ g (300 + 12 * i.val + 4 * c.val + 2))
      (g (300 + 12 * i.val + 4 * c.val + 1) ^^^ g (300 + 12 * i.val + 4 * c.val + 3)) = lwk c.val (m.sums i)
    rw [hv]
    simp only [msgN, i.isLt, dite_true, Fin.eta]
  · show (g 21 + BitVec.ofNat 64 1792 + BitVec.ofNat 64 384).toNat + 24 * (List.ofFn m.total).length ≤ 2 ^ 64
    rw [List.length_ofFn, addr_add, toNat_add_ofNat _ _ (by omega)]
    omega
  · have hl : ((List.ofFn m.total).flatMap E.toBytes).length = 96 := by
      rw [ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length]
      simp
    have he : i / 24 < (List.ofFn m.total).length := by simp; omega
    have e := ProverAsm.Bus.X64.ProductsInto.inBytes_getElem? (List.ofFn m.total) he
      (show i % 24 / 8 < 3 by omega) (show i % 8 < 8 by omega)
    rw [show 24 * (i / 24) + (8 * (i % 24 / 8) + i % 8) = i by omega, List.getElem?_eq_getElem hi,
      Option.some.injEq] at e
    rw [e]
    show d.get? (g 21 + BitVec.ofNat 64 1792 + BitVec.ofNat 64 384 + BitVec.ofNat 64 i) = _
    rw [addr_add (g 21 + BitVec.ofNat 64 1792), hb' (48 + (3 * (i / 24) + i % 24 / 8)) (by omega) (384 + i) (i % 8)
      (by omega) (by omega), show msgG (48 + (3 * (i / 24) + i % 24 / 8)) = 348 + (3 * (i / 24) + i % 24 / 8) by
        rw [mg (48 + (3 * (i / 24) + i % 24 / 8)) (by omega)]; omega]
    have hv := hT (3 * (i / 24) + i % 24 / 8) (by omega)
    simp only [show (3 * (i / 24) + i % 24 / 8) % 3 = i % 24 / 8 by omega,
      show (3 * (i / 24) + i % 24 / 8) / 3 = i / 24 by omega] at hv
    rw [hv, lwk_eq (by omega), List.getElem_ofFn]
  · rw [← hB]
    refine ProverAsm.Bus.X64.usizeAt_of_bytes fun t ht => ?_
    show d.get? (g 21 + BitVec.ofNat 64 1792 + BitVec.ofNat 64 480 + BitVec.ofNat 64 t) = _
    rw [addr_add (g 21 + BitVec.ofNat 64 1792)]
    simpa [msgG] using hb' 60 (by decide) (480 + t) t (by omega) ht
  · refine ProverAsm.Bus.X64.usizeAt_of_bytes fun t ht => ?_
    show d.get? (g 21 + BitVec.ofNat 64 1792 + BitVec.ofNat 64 488 + BitVec.ofNat 64 t) = _
    rw [addr_add (g 21 + BitVec.ofNat 64 1792)]
    simpa [msgG] using hb' 61 (by decide) (488 + t) t (by omega) ht


/-- **`flush`'s return** to the block current: the new block stored. -/
theorem r_step (hp : Placed code k) (hpre : VMessagePre lanes S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {M : Vertical.Message} {G : Vertical.Group} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) fr (frP S values ones eq task m0 j M G) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g', At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) bk
      (fun g d => LPm S values ones eq task m0 j { M with block := j / 2 ^ shiftOf eq } g d ∧
        (Slots G g ∧ (g 32).toNat = shiftOf eq)) g' st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, ⟨h22, h21, h19⟩, hI⟩, h46, hs, h32⟩ := hA.p
  refine At2.walk hp hA (cuts := gcuts) (jt := jt) wR ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  let env := fr.envAt k g st.data
  have keep : ∀ i, i ≠ 24 → gOf σR env i = g i := fun i hi => gOf_none (σR_none hi)
  have hr := fstep (B := bk) (σ := σR) (Q' := fun g' _ =>
      LoopQ values ones eq task m0 j { M with block := j / 2 ^ shiftOf eq } g' ∧ BaseG g' ∧
        AccInv accFacts g' (msgN M.sums) ∧ (Slots G g' ∧ (g' 32).toNat = shiftOf eq))
    hpre hS hA (fun h => h.1.1.1) rfl rfl rfl rfl hm hpc eR.1 (List.append_nil _).symm
    (fun a h => by obtain ⟨q, hq, -⟩ := h; cases hq) (by decide) (by decide) eR.2 ksS bk_kinds rfl ?_ ?_
    (fun q hq => by cases hq)
    ⟨hQ.reblock (fun i _ h => keep i h) (fun i _ => keep _ (by omega)) (by
        show (gOf σR env 24).toNat = _
        rw [gOf_some (by rfl : σR.lookup 24 = some (.var 46))]
        exact h46),
      ⟨by rw [keep 22 (by omega), keep 21 (by omega)]; exact h22, by rw [keep 21 (by omega)]; exact h21,
        by rw [keep 19 (by omega)]; exact h19⟩,
      accInv_ext (fun i _ => keep _ (by omega)) hI,
      fun s hs48 i hi => by rw [keep _ (by omega)]; exact hs s hs48 i hi, by rw [keep 32 (by omega)]; exact h32⟩
  · exact .done _ ⟨_, { hr with p := ⟨⟨⟨hr.p.1, hr.p.2.1⟩, hr.p.2.2.1, hr.p.2.2.2.1⟩, hr.p.2.2.2.2⟩ }⟩
  · intro r b len hr8 h
    obtain ⟨rfl, rfl, rfl⟩ := new8 (B := bk) rfl hr8 h
    show InK S inp (outs m0) labRs m0 .rd (gOf σR env 23) 80 ∧ 0 < 80
    rw [keep 23 (by omega), hQ.e23]
    exact eqh_obj hpre
  · intro _ q hq
    obtain rfl : q = (.var 23, 8, 0) := List.mem_singleton.mp hq
    show gOf σR env 23 = (bk.envAt k (gOf σR env) st'.data).base 8 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (bk.envAt k (gOf σR env) st'.data).regions[8]? = some (gOf σR env 23, 80) from rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end

end ProverAsm.Bus.X64.Products.VMessage
