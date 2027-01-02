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
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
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
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S [(reg m0 .rdi, 96)] m0)]

omit [Host] in
/-- **A `Message`'s words** (the local area's at 1792 at `flush`'s call, its copy at 2304 at the
exit): the accumulators' sums, the totals and the block of `m`, the `SplitEq`'s address, as `flush`
reads them. -/
theorem msg_words {g : Nat → BitVec 64} {d : DataMem} {a : BitVec 64}
    (hb : ∀ q < 62, ∀ t < 8, d.get? (a + BitVec.ofNat 64 (8 * q + t)) = some (Sym.byteOf (g (msgG q)) t))
    {m : Vertical.Message} (hI : AccInv accFacts g (msgN m.sums))
    (hT : ∀ i (h : i < 12), g (348 + i) = lwk (i % 3) (m.total ⟨i / 3, by omega⟩)) (hB : (g 24).toNat = m.block)
    (hnw : a.toNat + 512 ≤ 2 ^ 64) :
    MessageAt d a m ∧ UsizeAt d (off a 488) (g 23).toNat := by
  have hb' : ∀ q < 62, ∀ (o : Nat) t, o = 8 * q + t → t < 8 →
      d.get? (a + BitVec.ofNat 64 o) = some (Sym.byteOf (g (msgG q)) t) := by
    intro q hq o t ho ht
    rw [ho]
    exact hb q hq t ht
  have mg : ∀ q < 60, msgG q = 300 + q := fun q hq => by simp only [msgG, hq, ite_true]
  refine ⟨⟨fun i => sum4_of_words (w := fun c q => g (300 + 12 * i.val + 4 * c.val + q.val)) (fun c q t ht => ?_)
    fun c => ?_, ⟨?_, fun i hi => ?_⟩, ?_⟩, ?_⟩
  · show d.get? (a + BitVec.ofNat 64 (96 * i.val) + BitVec.ofNat 64 (32 * c.val + 8 * q.val + t)) = _
    rw [addr_add a]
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
  · show (a + BitVec.ofNat 64 384).toNat + 24 * (List.ofFn m.total).length ≤ 2 ^ 64
    rw [List.length_ofFn, toNat_add_ofNat _ _ (by omega)]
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
    show d.get? (a + BitVec.ofNat 64 384 + BitVec.ofNat 64 i) = _
    rw [addr_add a, hb' (48 + (3 * (i / 24) + i % 24 / 8)) (by omega) (384 + i) (i % 8)
      (by omega) (by omega), show msgG (48 + (3 * (i / 24) + i % 24 / 8)) = 348 + (3 * (i / 24) + i % 24 / 8) by
        rw [mg (48 + (3 * (i / 24) + i % 24 / 8)) (by omega)]; omega]
    have hv := hT (3 * (i / 24) + i % 24 / 8) (by omega)
    simp only [show (3 * (i / 24) + i % 24 / 8) % 3 = i % 24 / 8 by omega,
      show (3 * (i / 24) + i % 24 / 8) / 3 = i / 24 by omega] at hv
    rw [hv, lwk_eq (by omega), List.getElem_ofFn]
  · rw [← hB]
    refine ProverAsm.Bus.X64.usizeAt_of_bytes fun t ht => ?_
    show d.get? (a + BitVec.ofNat 64 480 + BitVec.ofNat 64 t) = _
    rw [addr_add a]
    simpa [msgG] using hb' 60 (by decide) (480 + t) t (by omega) ht
  · refine ProverAsm.Bus.X64.usizeAt_of_bytes fun t ht => ?_
    show d.get? (a + BitVec.ofNat 64 488 + BitVec.ofNat 64 t) = _
    rw [addr_add a]
    simpa [msgG] using hb' 61 (by decide) (488 + t) t (by omega) ht


/-- **`flush`'s return** to the block current: the new block stored. -/
theorem r_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {j : Nat} {M : Vertical.Message} {G : Vertical.Group} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) fr (frP S values ones eq task m0 j M G) g st) :
    Eventually C.tr (fun st => ∃ g', At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) bk
      (fun g d => LPm S values ones eq task m0 j { M with block := j / 2 ^ shiftOf eq } g d ∧
        (Slots G g ∧ (g 32).toNat = shiftOf eq)) g' st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, ⟨h22, h21, h19⟩, hI⟩, h46, hs, h32⟩ := hA.p
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := gcuts) (jt := jt) wR ⟨trivial, trivial⟩ ?_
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


/-- **The block's test**: the group's block the message's, to the block current; else `flush`, then
to the block current with the new block. The message there is `preM j`. -/
theorem t_step (hp : Placed code k) (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {Sf : Nat} (hF : FlushSpecW C Sf) (hSf : Sf + 5816 ≤ S)
    {j : Nat} {G : Vertical.Group} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) bt
      (fun g d => LP S values ones eq task m0 j j g d ∧ Slots G g) g st) :
    Eventually C.tr (fun st =>
      ∃ g', At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) bk
        (fun g d => LPm S values ones eq task m0 j (preM values ones eq task j) g d ∧
          (Slots G g ∧ (g 32).toNat = shiftOf eq)) g' st) st := by
  obtain ⟨⟨⟨hB, hQ⟩, ⟨h22, h21, h19⟩, hI⟩, hs⟩ := hA.p
  have hf := hA.fixed
  have hst := TaskPre.stack hpre.1
  have hlt := locTop_le hpre hS
  have t21 := hB.loc
  let env := bt.envAt k g st.data
  have h6 : env.regions[6]? = some (g 21, 5696) := rfl
  have hb8 : env.base 8 = envW m0 1 := by
    rw [Env.base_eq (show env.regions[8]? = some (g 23, 80) from rfl), hQ.e23]
  have hsh := shift_lt hpre
  have eS : shS.eval env = BitVec.ofNat 64 (shiftOf eq) := shS_eval hpre (by omega) hB rfl hb8
  have hblk := hQ.blk
  have hBlt : (msgAt values ones eq task j).block < 2 ^ 64 := hblk ▸ (g 24).isLt
  have hj : j / 2 ^ shiftOf eq < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hQ.grp ▸ (g 29).isLt)
  have ec : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 29) (shS.eval env)) (g 24) =
      decide (j / 2 ^ shiftOf eq = (msgAt values ones eq task j).block) := by
    rw [eS, shr_grp hQ.grp hsh, beq64, ofNat_toNat64 (g 24), hblk]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun e => ofNat_inj hj hBlt e, fun e => by rw [e]⟩
  have e32 : (gOf σT env 32).toNat = shiftOf eq := by
    rw [gOf_some (by rfl : σT.lookup 32 = some shS), eS, toNat_of (by omega)]
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.1.1) (cuts := gcuts) (jt := jt) wT ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the group's block the message's
    have c := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 29) (shS.eval env)) (g 24) = true at c
    rw [ec, decide_eq_true_eq] at c
    have hr := lstep (B := bk) (al := eqAl) (n' := j)
      (X' := fun g' => Slots G g' ∧ (g' 32).toNat = shiftOf eq) hpre hS hA rfl rfl rfl rfl hm hpc eT
      (by simp [σT]) ksS bk_kinds rfl ?_ ?_ (fun q hq => by cases hq) rfl
      ⟨fun s hs48 i hi => by rw [gOf_none (σT_none (by omega))]; exact hs s hs48 i hi, e32⟩
    · refine .done _ ⟨gOf σT env, ?_⟩
      rw [preM_same c]
      exact hr
    · intro r b len hr8 h
      obtain ⟨rfl, rfl, rfl⟩ := new8 (B := bk) rfl hr8 h
      show InK S inp (outs m0) labRs m0 .rd (gOf σT env 23) 80 ∧ 0 < 80
      rw [show gOf σT env 23 = g 23 from gOf_none (σT_none (by omega)), hQ.e23]
      exact eqh_obj hpre
    · intro q hq
      obtain rfl : q = (.var 23, 8, 0) := List.mem_singleton.mp hq
      show gOf σT env 23 = (bk.envAt k (gOf σT env) st'.data).base 8 + BitVec.ofInt 64 0
      rw [Env.base_eq (show (bk.envAt k (gOf σT env) st'.data).regions[8]? = some (gOf σT env 23, 80) from rfl),
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- `flush`
    have c := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 29) (shS.eval env)) (g 24) = false at c
    rw [ec, decide_eq_false_iff_not] at c
    obtain ⟨hr1, hr2⟩ := wT1_regs
    have hrsp : rspOf st1.data = g 21 - 8#64 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hr1]
      show env.base 6 + BitVec.ofInt 64 (-8) = _
      rw [Env.base_eq h6, show BitVec.ofInt 64 (-8) = -8#64 by decide, ← BitVec.sub_eq_add_neg]
    have hrdi : reg st1.data .rdi = g 21 + BitVec.ofNat 64 1792 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr2]
      show env.base 6 + BitVec.ofInt 64 1792 = _
      rw [Env.base_eq h6]
      rfl
    have hbyte : ∀ q < 62, ∀ t < 8, st1.data.dmem.get? (g 21 + BitVec.ofNat 64 (1792 + 8 * q + t)) =
        some (Sym.byteOf (g (msgG q)) t) := by
      intro q hq t ht
      have hk := hA.m.known _ (msg_mem q hq) t ht
      rw [Env.base_eq h6] at hk
      rw [hm.mem 6 (g 21) 5696 h6 _ (by omega)]
      unfold memByte
      rw [show 1792 + 8 * q + t = 1792 + (8 * q + t) by omega, wT1_free _ (by omega),
        show 1792 + (8 * q + t) = 1792 + 8 * q + t by omega]
      exact hk
    have hnw : (g 21).toNat + 1792 + 512 ≤ 2 ^ 64 := by omega
    obtain ⟨hMA, hE⟩ := msg_words (a := g 21 + BitVec.ofNat 64 1792)
      (fun q hq t ht => by rw [addr_add, ← Nat.add_assoc]; exact hbyte q hq t ht) hI hQ.tot hblk (by
        rw [toNat_add_ofNat _ _ (by omega)]; omega)
    have eo : (g 21 + BitVec.ofNat 64 1792).toNat = (g 21).toNat + 1792 := toNat_add_ofNat _ _ (by omega)
    have l8 : (g 21 - 8#64).toNat = (g 21).toNat - 8 :=
      ProverAsm.Commit.X64.toNat_sub_ofNat (n := 8) (by omega)
    refine Eventually.bindR (vcall (Sc := Sf) (B := fr) (l := flushLabel)
      (P' := frP S values ones eq task m0 j (Vertical.Message.flush eq (msgAt values ones eq task j)) G)
      (Pc := FlushPre Sf eq (msgAt values ones eq task j))
      (Qc := FlushPost Sf eq (msgAt values ones eq task j)) hpre hS hSf
      (hF eq _) rfl rfl hA (fun h => h.1.1.1) hm hpc hrsp (o := 1792) (n := 480) (by omega)
      (fun q hq => flushW_sub hrdi hq) ?_ ?_ eFl.1 eFl.2 ?_) fun st2 h => ?_
    · intro hstk hdf hmem
      have hk : ∀ a, inp a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha =>
        hmem a (inp_not_wr hpre (by omega) ha)
      have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
      have hr1 : (rspOf st1.data).toNat = (g 21).toNat - 8 := by rw [hrsp, l8]
      obtain ⟨hnwE, hapE⟩ := splitEq_apart hpre (by omega) (a := g 21 + BitVec.ofNat 64 1792)
        (by rw [eo]; omega) (by rw [eo]; omega)
      obtain ⟨htab, haptab⟩ := TaskPre.flush_tables hpre.1 (by simp) (Sf := Sf) hmem hk1 (by rw [hr1]; omega)
        (by rw [hr1]; omega)
        (a := g 21 + BitVec.ofNat 64 1792) (by rw [eo]; omega) (by rw [eo]; omega)
      refine ⟨hstk, by rw [hrdi]; exact hMA, by rw [hrdi, eo]; omega, msgAt_block_lt hpre.2.2.1 hpre.2.2.2.2.1
        (by have := hQ.hi; have : lastG values task ≤ (values.size + 63) / 64 := Nat.min_le_right _ _; omega),
        ⟨envW m0 1, by rw [hrdi, ← hQ.e23]; exact hE, (splitEq_keep hpre hk).1, hnwE, by rw [hrdi]; exact hapE,
          fun p ⟨q, hq, hin⟩ hin2 => ?_⟩, ?_, htab, by rw [hrdi]; exact haptab⟩
      · apply inp_not_wr hpre (by omega) ((splitEq_keep hpre hk).2 q p hq hin)
        left
        rw [scratch_iff hpre]
        rw [hrdi, inRange_iff (by rw [eo]; omega), eo] at hin2
        omega
      · refine ⟨by unfold NoWrap; rw [hrdi, eo]; omega, ?_⟩
        unfold Apart
        rw [hrdi, hrsp, eo, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [l8]; omega), l8]
        omega
    · rintro m' ⟨-, hso, hsv, hdf⟩
      refine ⟨by rw [hrdi] at hso; exact hso, hsv.2, hsv.1, by rw [hdf]; exact hm.df.trans hB.df⟩
    · intro st2 hq hmem2 hdf2 _
      obtain ⟨hMA2, -, hsv2, -⟩ := hq
      rw [hrdi] at hMA2
      have low : ∀ i, (i < 300 ∧ i ≠ 32 ∧ i ≠ 46) ∨ 360 ≤ i → gC σFl [] resF env st2.data i = g i :=
        fun i hi => gC_low (resF_none (by omega)) (σFl_none (by omega) (by omega))
      have hB' : Bs S m0 (gC σFl [] resF env st2.data) st2.data :=
        ⟨hdf2, hmem2, by rw [low 21 (by omega)]; exact hB.loc,
          by rw [low 22 (by omega), low 21 (by omega)]; exact hB.ret, by rw [low 18 (by omega)]; exact hB.got,
          by rw [low 19 (by omega)]; exact hB.tab, by rw [low 20 (by omega)]; exact hB.one⟩
      have hf' : Fixed m0 48 (gC σFl [] resF env st2.data) := hf.of_low fun i hi => low i (by omega)
      have hk2 : Kept m0.dmem st2.data.dmem := hA.kept.trans ((hm.kept_ro hA.wf).trans hsv2.2)
      have gw : ∀ kk < 4, ∀ w : Fin 3 → Fin 4 → BitVec 64,
          WordsAt st2.data.dmem (off (g 21 + BitVec.ofNat 64 1792) (96 * kk)) w →
          ∀ c (hc : c < 3) q (hq : q < 4), gC σFl [] resF env st2.data (300 + 12 * kk + 4 * c + q) = w ⟨c, hc⟩ ⟨q, hq⟩ := by
        intro kk hkk w hw c hc q hq
        have e := resF_find (12 * kk + 4 * c + q) (by omega)
        rw [show 300 + (12 * kk + 4 * c + q) = 300 + 12 * kk + 4 * c + q by omega] at e
        rw [gC_res e, Env.base_eq h6]
        apply ProverAsm.Commit.X64.word_of_bytes
        intro t ht
        have := hw ⟨c, hc⟩ ⟨q, hq⟩ t ht
        simp only [off] at this
        rw [msg_addr] at this
        rw [addr_add, show 1792 + 8 * (12 * kk + 4 * c + q) + t = 1792 + (96 * kk + (32 * c + 8 * q + t)) by omega]
        exact this
      refine ⟨fresh_by hpre.1 (labs_ok hpre) (by omega) hk2 ksS fr_kinds (fun r b len hr h => ?_)
        (fun r b len hr h => ?_), ?_, ?_, ⟨⟨⟨hB', ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
      · exfalso
        rw [Cut.regions_get, List.getElem?_eq_none (by
          show (baseRs ++ [eqR]).length ≤ r; simp [baseRs]; omega)] at h
        cases h
      · rcases (show r < 8 ∨ r = 8 by omega) with hr8 | rfl
        · have := base_inK hpre hS hB' hf' (c := fr) rfl r hr8 b len h
          rwa [show ksS.getD r .frm = ksB.getD r .frm by
            simp only [ksS, List.getD_eq_getElem?_getD, List.getElem?_append_left (show r < ksB.length by
              simp [ksB]; omega)]]
        · obtain ⟨-, rfl, rfl⟩ := new8 (B := fr) rfl (le_refl 8) h
          show InK S inp (outs m0) labRs m0 .rd (gC σFl [] resF env st2.data 23) 80 ∧ 0 < 80
          rw [low 23 (by omega), hQ.e23]
          exact eqh_obj hpre
      · intro q hq
        rw [show fr.aliases = [(.ptr 6 (-8), 7, 0), (.var 23, 8, 0)] from rfl] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact base_alias hB' (B := fr) rfl
        · show gC σFl [] resF env st2.data 23 = (fr.envAt k (gC σFl [] resF env st2.data) st2.data).base 8 +
            BitVec.ofInt 64 0
          rw [Env.base_eq (show (fr.envAt k (gC σFl [] resF env st2.data) st2.data).regions[8]? =
            some (gC σFl [] resF env st2.data 23, 80) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
            BitVec.add_zero]
      · intro q hq
        exact base_bounds hpre hS hB' (B := fr) rfl q hq
      · -- `LoopQ` of the flushed message
        refine ⟨by rw [low 23 (by omega)]; exact hQ.e23, by rw [low 25 (by omega)]; exact hQ.e25,
          by rw [low 26 (by omega)]; exact hQ.e26, by rw [low 27 (by omega)]; exact hQ.e27,
          by rw [low 28 (by omega)]; exact hQ.e28, by rw [low 31 (by omega)]; exact hQ.e31,
          by rw [low 29 (by omega)]; exact hQ.grp, by rw [low 30 (by omega)]; exact hQ.r13, hQ.lo, hQ.hi,
          by rw [low 24 (by omega)]; exact hblk, fun i hi => ?_⟩
        have e := resF_find (48 + i) (by omega)
        rw [show 300 + (48 + i) = 348 + i by omega] at e
        rw [gC_res e, Env.base_eq h6, show 1792 + 8 * (48 + i) = 1792 + (384 + (24 * (i / 3) + 8 * (i % 3))) by omega,
          ← msg_addr]
        have := word_of_esAt hMA2.2.1 (e := i / 3) (c := i % 3) (by simp; omega) (by omega)
        simp only [off] at this
        rw [this, List.getElem_ofFn]
      · exact ⟨by rw [low 22 (by omega), low 21 (by omega)]; exact h22, by rw [low 21 (by omega)]; exact h21,
          by rw [low 19 (by omega)]; exact h19⟩
      · intro kk hk c hc
        obtain ⟨w, hw, hred⟩ := words_of_sum4 (hMA2.1 ⟨kk, hk⟩)
        refine ⟨_, _, _, _, accGhost kk hk c hc 0 (by decide), accGhost kk hk c hc 1 (by decide),
          accGhost kk hk c hc 2 (by decide), accGhost kk hk c hc 3 (by decide), ?_⟩
        rw [gw kk hk w hw c hc 0 (by decide), gw kk hk w hw c hc 1 (by decide), gw kk hk w hw c hc 2 (by decide),
          gw kk hk w hw c hc 3 (by decide)]
        simp only [msgN, hk, dite_true]
        exact hred ⟨c, hc⟩
      · rw [gC_sym (resF_none (by omega)) (by rfl : σFl.lookup 46 = some (.bin .shr .W64 (.var 29) shS))]
        show (BinOp.apply .shr .W64 (g 29) (shS.eval env)).toNat = _
        rw [eS, shr_grp hQ.grp hsh, toNat_of hj]
      · exact fun s hs48 i hi => by rw [low _ (by omega)]; exact hs s hs48 i hi
      · rw [gC_sym (resF_none (by omega)) (by rfl : σFl.lookup 32 = some shS), eS, toNat_of (by omega)]
    · refine Eventually.monoR (r_step hp hpre hS h) fun st3 ⟨g3, h3⟩ => ⟨g3, ?_⟩
      rw [preM_new c]
      exact h3

end

end

end ProverAsm.Bus.X64.Products.VMessage
