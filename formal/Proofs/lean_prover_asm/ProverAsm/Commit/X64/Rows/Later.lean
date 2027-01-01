module

public import ProverAsm.Commit.X64.Rows.RbLink
import ProverAsm.Commit.X64.Keep.PubCall
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, after a dispatch: the walk starts again

A dispatch changes memory that a cut from the entry cannot describe. After it the walk starts again from a machine `m0` with the
registers of the entry and the memory `d` of that point, and from a runtime state `σv`: the runtime's at that point, or
one that owns also the blocks that the code is about to free.

- `gl`, `AtSite.ground`: the regions that the code reads are not `σv`'s;
- `AtSite.armPre`: what every arm reads of its precondition, at the later point;
- `again`: a cut of the new walk, from the cut before.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.RowsDisp

set_option Elab.async false

@[expose] public section

/-- The regions that the code reads: the objects of the arguments, the stack argument, the GOT slots. -/
def gl [Kraken.Labels] (ps : List Nat) (len : Nat) (m : MachineData) : List (BitVec 64 × Nat) :=
  objs ps len (reg m .rcx) m ++ [(off (rspOf m) 8, 8), (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (gotAddr "free", 8)]

/-- The symbolic values that two cuts read alike, whose ghosts agree off `ex`. -/
def symOk (ex : List Nat) : Sym → Bool
  | .var j => !ex.contains j
  | .ptr r _ => decide (r < 7)
  | .lit _ => true
  | .label _ => true
  | .bin _ _ (.var a) (.lit _) => !ex.contains a
  | _ => false

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S N start n : Nat} {σ0 σ σv : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {m0 : MachineData}
  {L : List (BitVec 64 × Nat)} {ls : Nat → BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop}
  {d : DataMem}

omit [Host] in
/-- The objects of the arguments are regions of the contract. -/
theorem objs_rows [Kraken.Labels] {ev tb : BitVec 64} {r : BitVec 64 × Nat}
    (hr : r ∈ (objs ps msg.length (reg m0 .rcx) m0).tail) :
    r ∈ (rowsRegions m0 msg.length ps.length ev tb N ++ ProverAsm.Statement.tableRegions runLayersTables).tail := by
  have key : ∀ (a x c p y : BitVec 64 × Nat) (cb rest ts : List (BitVec 64 × Nat)), r ∈ [y, x, p, c] →
      r ∈ (([a, x, c, p] ++ cb ++ (y :: rest)) ++ ts).tail := fun a x c p y cb rest ts h => by
    simp only [List.cons_append, List.nil_append, List.tail_cons, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h ⊢
    tauto
  rw [rowsRegions, nttRegions]
  exact key _ _ _ _ _ _ _ _ hr

/-- **What the code reads is as it was, and neither the runtime's nor a block's.** -/
theorem AtSite.ground (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hW : ArmPre rt S σ0 N n ps msg (reg m0 .rcx) m0)
    (hown : ∀ q, σv.own q → σ.own q ∨ InRegions L q) :
    ∀ r ∈ gl ps msg.length m0, NoWrap r.1 r.2 ∧ ∀ i < r.2, Mine [] σv S { m0 with dmem := d } (off r.1 i) := by
  have hla := h.since.disp.1.2.1
  have hgot := h.since.disp.1.2.2
  have mk : ∀ {q : BitVec 64}, (d.get? q).isSome → ¬σ.own q → ¬InRegions L q → ¬scratchRet m0 S q →
      Mine [] σv S { m0 with dmem := d } q := fun h1 h2 h3 h4 =>
    ⟨h1, fun ho => (hown _ ho).elim h2 h3, h4, not_inRegions_nil⟩
  have hLrt : ∀ q, InRegions L q → RtMem σ0 T sc.lines m0.dmem q := fun q ⟨b, hb, hq⟩ => (h.block hb hq).1
  have safe : ∀ {q : BitVec 64}, Mine [] σ0 S m0 q → ¬RtMem σ0 T sc.lines m0.dmem q →
      Mine [] σv S { m0 with dmem := d } q := fun hm hr =>
    mk (h.since.kept _ hr hm.1) (fun ho => hr (h.since.rtMem (.inl ho))) (fun hl => hr (hLrt _ hl)) hm.2.2.1
  have hO : ∀ q, InRegions L q → ∃ b ∈ L, InRange b.1 b.2 q := fun _ h => h
  obtain ⟨-, -, -, -, ev, tb, hN, -, hr8, -⟩ := h.pre
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · have hob := (hW.apart r hr).1.1
    refine ⟨hob, fun i hi => ?_⟩
    have hin : InRange r.1 r.2 (off r.1 i) := inRange_lt hi
    have hmine : Mine [] σ0 S m0 (off r.1 i) := hW.mine h.stack hr hi
    by_cases hres : r = (reg m0 .rdi, 24)
    · subst hres
      refine safe hmine fun hr => ?_
      obtain ⟨hm, ho, -, -⟩ := hmine
      rcases hr with hr | hr | ⟨j, hj, hr⟩
      · exact ho hr
      · exact not_none_of_some hm hr
      · obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hscr, -, -⟩ := h.pre
        exact hscr _ (Ood.inScratch_regions hj (.inr hr)) ⟨(reg m0 .rdi, 24), List.mem_append_left _ (by
          rw [rowsRegions, List.cons_append, List.cons_append]; exact List.mem_cons_self), hin⟩
    · have hmem : r ∈ (rowsRegions m0 msg.length ps.length ev tb N ++
          ProverAsm.Statement.tableRegions runLayersTables).tail := by
        rcases List.mem_cons.mp hr with h | h
        · exact absurd h hres
        · exact objs_rows h
      have hf := (h.region (nt := 1) hO hN hmem (fun i hi => hW.mapped r hr i hi)).2 _ hin
      obtain ⟨f1, f2, -, -, -, -, f7, f8⟩ := hf
      exact mk f8 f1 f7 f2
  · have gt : ∀ l ∈ runtimeSyms, NoWrap (gotAddr l) 8 ∧ ∀ i < 8, Mine [] σv S { m0 with dmem := d } (off (gotAddr l) i) :=
      fun l hl => ⟨(hgot.1 l hl).2.1, fun i hi => mk (by rw [off, GotSlots.byte hgot hl hi]; rfl) ((hgot.1 l hl).2.2 i hi)
        (fun ⟨b, hb, hq⟩ => hgot.2.1 b (h.live b hb) l hl i hi hq) (h.ctx.got l hl i hi)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · refine ⟨h.more.arg.1.1, fun i hi => ?_⟩
      have hb := h.more.argByte _ (inRange_lt (a := off (rspOf m0) 8) hi)
      exact safe hb.mine hb.not_rt
    · exact gt "malloc" (by simp [runtimeSyms])
    · exact gt "memcpy" (by simp [runtimeSyms])
    · exact gt "free" (by simp [runtimeSyms])

/-- **The stack is the code's**, and the machine keeps the calling rule's state. -/
theorem AtSite.ctxLater (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hown : ∀ q, σv.own q → σ.own q ∨ InRegions L q) : Ctx 608 S [] σv { m0 with dmem := d } := by
  have hrt : ∀ q, σv.own q → RtMem σ0 T sc.lines m0.dmem q := fun q hq => (hown q hq).elim
    (fun h' => h.since.rtMem (.inl h')) fun ⟨b, hb, hx⟩ => (h.block hb hx).1
  have hstk : ∀ q, scratchRet m0 S q → ¬RtMem σ0 T sc.lines m0.dmem q := fun q hq hr => by
    obtain ⟨hm, ho⟩ := stack_ok h.ctx hq
    rcases hr with hr | hr | ⟨i, hi, hr⟩
    · exact ho hr
    · exact not_none_of_some hm hr
    · exact h.more.dispatch.2.1 q (Ood.inScratch_regions hi (.inr hr)) hq
  exact ⟨⟨h.ctx.stk.1, h.ctx.stk.2.1, fun i hi =>
      have hq : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := inRange_lt hi
      h.since.kept _ (hstk _ hq) (stack_ok h.ctx hq).1⟩,
    fun q hq ho => hstk q hq (hrt q ho), h.ctx.got, h.stack, fun a ha => absurd ha not_inRegions_nil⟩

/-- **What every arm reads of its precondition, at the later point**, with the runtime's state there. -/
theorem AtSite.armPre (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hW : ArmPre rt S σ0 N n ps msg (reg m0 .rcx) m0) :
    ArmPre rt S σ N n ps msg (reg m0 .rcx) { m0 with dmem := d } := by
  have hG := h.ground (σv := σ) hW fun _ => .inl
  have hcl := hW.cnt_lt
  have hC := h.ctxLater (σv := σ) fun _ => .inl
  obtain ⟨-, -, -, -, ev, tb, hN, -⟩ := h.pre
  have sm : ∀ {r : BitVec 64 × Nat}, r ∈ (objs ps msg.length (reg m0 .rcx) m0).tail → ∀ i < r.2,
      d.get? (off r.1 i) = m0.dmem.get? (off r.1 i) := fun {r} hr i hi => by
    have hr' := List.mem_of_mem_tail hr
    refine h.since.keeps h.pre h.wr (region_byte h.pre hN (r := r) (objs_rows hr) (inRange_lt hi) (hW.mapped r hr' i hi))
  have us : ∀ {r : BitVec 64 × Nat} {o v : Nat}, r ∈ (objs ps msg.length (reg m0 .rcx) m0).tail → o + 8 ≤ r.2 →
      UsizeAt m0.dmem (off r.1 o) v → UsizeAt d (off r.1 o) v := fun {r o v} hr ho hv =>
    ProverAsm.Bus.X64.UsizeAt.of_eq hv fun i hi => by
      have := sm hr (o + i) (by omega)
      simpa only [off, addr_add] using this
  have hob := fun r (hr : r ∈ objs ps msg.length (reg m0 .rcx) m0) => hG r (List.mem_append_left _ hr)
  have harg := hG (off (rspOf m0) 8, 8) (List.mem_append_right _ List.mem_cons_self)
  exact
    { rtPre := ⟨hC.stk, h.since.disp.1.1, h.since.disp.1.2.1, hC.own, h.since.disp.1.2.2, hC.got⟩
      df := hW.df
      al := hW.al
      dim := us (r := (reg m0 .rsi, 48)) (by simp [objs]) (by simp) hW.dim
      cwN := us (r := (reg m0 .rdx, 72)) (by simp [objs]) (by simp) hW.cwN
      cwn := us (r := (reg m0 .rdx, 72)) (by simp [objs]) (by simp) hW.cwn
      cnt := hW.cnt.of_agree fun i hi => h.since.keeps h.pre h.wr (h.more.argByte _ (inRange_lt hi))
      pos := fun i hi => us (r := (reg m0 .r9, 8 * ps.length)) (by simp [objs]) (by show 8 * i + 8 ≤ 8 * ps.length; omega) (hW.pos i hi)
      lt := hW.lt
      n0 := hW.n0
      ps0 := hW.ps0
      mapped := fun r hr i hi => ((hob r hr).2 i hi).1
      apart := fun r hr => ⟨(hW.apart r hr).1, fun i hi => ((hob r hr).2 i hi).2.1, (hW.apart r hr).2.2⟩
      res := hW.res
      arg := ⟨hW.arg.1, fun i hi => (harg.2 i hi).2.1, hW.arg.2.2⟩
      size := hW.size
      few := hW.few }

/-! ## A cut of the new walk -/

omit [Host] in
theorem symOk_eval [Kraken.Labels] {ex : List Nat} {e e' : Env} {y : Sym} (h : symOk ex y = true)
    (hv : ∀ j, j ∉ ex → e'.vars j = e.vars j) (hb : ∀ r < 7, e'.base r = e.base r) : y.eval e' = y.eval e := by
  unfold symOk at h
  split at h
  · rename_i j
    exact hv j (by simpa using h)
  · rename_i r o
    show e'.base r + _ = e.base r + _
    rw [hb r (by simpa using h)]
  · rfl
  · rfl
  · rename_i o w a b
    show BinOp.apply o w (e'.vars a) _ = BinOp.apply o w (e.vars a) _
    rw [hv a (by simpa using h)]
    rfl
  · cases h

omit [Host] in
/-- The first seven regions of two cuts of the walk are the same. -/
theorem regions7 {c B : Cut2} {g g' : Nat → BitVec 64} (hc : c.rs.take 7 = rs1) (hB : B.rs.take 7 = rs1)
    (hg : ∀ j ≤ 20, g' j = g j) {r : Nat} (hr : r < 7) : (B.regions g')[r]? = (c.regions g)[r]? := by
  have e1 : B.rs[r]? = rs1[r]? := by rw [← hB, List.getElem?_take_of_lt hr]
  have e2 : c.rs[r]? = rs1[r]? := by rw [← hc, List.getElem?_take_of_lt hr]
  show (B.rs.map _)[r]? = (c.rs.map _)[r]?
  rw [List.getElem?_map, List.getElem?_map, e1, e2]
  match r, hr with
  | 0, _ => exact congrArg (fun x => some (x, 616)) (hg 17 (by decide))
  | 1, _ => exact congrArg (fun x => some (x, 24)) (hg 5 (by decide))
  | 2, _ => exact congrArg (fun x => some (x, 48)) (hg 4 (by decide))
  | 3, _ => exact congrArg (fun x => some (x, 72)) (hg 3 (by decide))
  | 4, _ => exact congrArg (fun x => some (x, 8)) (hg 18 (by decide))
  | 5, _ => exact congrArg (fun x => some (x, 8)) (hg 19 (by decide))
  | 6, _ => exact congrArg (fun x => some (x, 8)) (hg 20 (by decide))

theorem base7 {c B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData} (hc : c.rs.take 7 = rs1)
    (hB : B.rs.take 7 = rs1) (hg : ∀ j ≤ 20, g' j = g j) {r : Nat} (hr : r < 7) :
    (B.envAt k g' d').base r = (c.envAt k g d).base r := by
  have he := regions7 hc hB hg hr
  obtain ⟨⟨b, z⟩, hb⟩ : ∃ x, (c.regions g)[r]? = some x := by
    have e2 : c.rs[r]? = rs1[r]? := by rw [← hc, List.getElem?_take_of_lt hr]
    have h7 : r < rs1.length := by simpa [rs1, rs0] using hr
    refine ⟨(g rs1[r].1, rs1[r].2), ?_⟩
    show (c.rs.map fun p => (g p.1, p.2))[r]? = _
    rw [List.getElem?_map, e2, List.getElem?_eq_getElem h7]
    rfl
  exact (Env.base_eq (show (B.envAt k g' d').regions[r]? = some (b, z) from he.trans hb)).trans
    (Env.base_eq (show (c.envAt k g d).regions[r]? = some (b, z) from hb)).symm

/-- **The words of the new cut**: those of the cut before whose bytes are kept, and the words `nw`. -/
theorem words_again {c B : Cut2} {g g' : Nat → BitVec 64} {st0 st : MachineState} (ex : List Nat) (nw : List Write)
    (hm : Match (c.envAt k g st0.data) c.S st0.data) (hwf : st0.data.dmem = (c.envAt k g st0.data).mem0)
    (hc : c.rs.take 7 = rs1) (hB : B.rs.take 7 = rs1) (hg : ∀ j ≤ 20, g' j = g j) (hv : ∀ j, j ∉ ex → g' j = g j)
    (hw : ∀ w ∈ B.words, (w ∈ c.words ∧ w.r < 7 ∧ symOk ex w.v = true) ∨ w ∈ nw)
    (hkeep : ∀ w ∈ B.words, w ∈ c.words → ∀ i < w.n,
      st.data.dmem.get? ((c.envAt k g st0.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        st0.data.dmem.get? ((c.envAt k g st0.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hnw : ∀ w ∈ nw, ∀ i < w.n, st.data.dmem.get? ((B.envAt k g' st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w.v.eval (B.envAt k g' st.data)) i)) :
    ∀ w ∈ B.words, ∀ i < w.n, st.data.dmem.get? ((B.envAt k g' st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w.v.eval (B.envAt k g' st.data)) i) := fun w hw' i hi => by
  rcases hw w hw' with ⟨h1, h2, h3⟩ | h
  · rw [base7 (k := k) (d := st0.data) (d' := st.data) hc hB hg h2,
      symOk_eval (e := c.envAt k g st0.data) (e' := B.envAt k g' st.data) h3 hv
        (fun r hr => base7 (k := k) (d := st0.data) (d' := st.data) hc hB hg hr), hkeep w hw' h1 i hi, hwf]
    exact hm.known w h1 i hi
  · exact hnw w h i hi

/-- **The walk starts again at the cut `B`**, from the machine with the memory `d`. The state has the registers and the
words of `B`; the regions are those of the cut before, `c`, and `B`'s own. -/
theorem again {c B : Cut2} {P Q : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st0 st : MachineState} {O O' : BitVec 64 → Prop} {H H' : (Nat → BitVec 64) → BitVec 64 → Prop}
    {rel0 rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 608 O H c P g st0 rel0) (hc : c.rs.take 7 = rs1) (hd : st.data.dmem = d)
    (hpc : st.pc = Host.addrOf (k + B.i)) (hB : B.rs.take 7 = rs1) (hbn : B.born = [])
    (hro : ∀ r < 7, r ∈ c.ro → r ∈ B.ro) (hg : ∀ j ≤ 20, g' j = g j)
    (hret : ∀ i < 8, (d.get? (off (rspOf m0) i)) = m0.dmem.get? (off (rspOf m0) i))
    (hold : ∀ r < 7, ∀ b z, (c.regions g)[r]? = some (b, z) → ∀ i < z, (d.get? (off b i)).isSome ∧ ¬O' (off b i))
    (hex : ∀ r, 7 ≤ r → ∀ b z, (B.regions g')[r]? = some (b, z) → r ∈ B.ro ∧ NoWrap b z ∧
      (∀ i < z, (d.get? (off b i)).isSome ∧ ¬O' (off b i)) ∧
      ∀ r' b' z', r' ∉ B.ro → (B.regions g')[r']? = some (b', z') → Apart b' z' b z)
    (hm : Match (B.envAt k g' st.data) B.S st.data) (hq : Q g' st.data) :
    At2 k { m0 with dmem := d } 608 O' H' B Q g' st rel := by
  have hreg : ∀ r < 7, (B.regions g')[r]? = (c.regions g)[r]? := fun r hr => regions7 hc hB hg hr
  refine ⟨hpc, ⟨fun r => ?_, ?_, ?_⟩, ⟨fun r b z hb => ?_, fun r b z hb i hi => ?_, fun r r' b b' z z' hr hne hb hb' => ?_⟩,
    hm, Kept.toRel (by rw [hd]; exact Kept.refl _), by rw [hd]; exact SameOutside.refl _ _, (fun r b z hb _ i hi => ?_),
    (fun r hr => by rw [hbn] at hr; cases hr), hq⟩
  · rw [hg _ (by cases r <;> decide)]; exact hA.fixed.regs r
  · rw [hg 16 (by decide), hA.fixed.ret]
    exact (ProverAsm.Commit.X64.Keep.word_same fun i hi => hret i hi).symm
  · rw [hg 17 (by decide)]; exact hA.fixed.base
  · rcases Nat.lt_or_ge r 7 with h7 | h7
    · exact hA.wf.noWrap r b z ((hreg r h7).symm.trans hb)
    · exact (hex r h7 b z hb).2.1
  · show (st.data.dmem.get? _).isSome
    rw [hd]
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · exact (hold r h7 b z ((hreg r h7).symm.trans hb) i hi).1
    · exact ((hex r h7 b z hb).2.2.1 i hi).1
  · rcases Nat.lt_or_ge r 7 with h7 | h7
    · rcases Nat.lt_or_ge r' 7 with h7' | h7'
      · exact hA.wf.disjointOf r r' b b' z z' (fun h => hr (hro r h7 h)) hne ((hreg r h7).symm.trans hb)
          ((hreg r' h7').symm.trans hb')
      · exact (hex r' h7' b' z' hb').2.2.2 r b z hr hb
    · exact absurd (hex r h7 b z hb).1 hr
  · rcases Nat.lt_or_ge r 7 with h7 | h7
    · exact (hold r h7 b z ((hreg r h7).symm.trans hb) i hi).2
    · exact ((hex r h7 b z hb).2.2.1 i hi).2

end

#guard_axioms AtSite.armPre
#guard_axioms again

end

end ProverAsm.Commit.X64.Rows
