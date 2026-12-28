module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.PushMem
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Coll.Facts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# `Program::new`'s push (`.LBB188_310`): the sorted `Vec` onto `bytecode.blocks`

From `psh` the code copies the `Vec`'s words through the frame and stops at the store into
`bytecode.blocks`' slot `cj` (`pu`, the slot a region); it stores the `Vec` there, counts it and
goes to the next block (`chunk`, words left) or to `fin`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64 (usizeAt_of_bytes word_at)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

variable {rel : Option (BitVec 64 → Prop)}

sym_walk wPsh := run code jt cuts pshK.i pshK.S

sym_walk wPu := run code jt cuts pu.i pu.S

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **At `pu`**: as at `psh`, ghost `90` the slot `cj`'s address. -/
def PPu (cj : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PPsh rt r cj g d ∧ g 90 = g 65 + BitVec.ofNat 64 (24 * cj)

end

theorem psh_rs_ghost : ∀ (j : Nat) (q : Nat × Nat), pshK.rs[j]? = some q → q.1 ≠ 90 := by
  intro j q h
  have hm : q ∈ pshK.rs := List.mem_of_getElem? h
  have : ∀ p ∈ pshK.rs, p.1 ≠ 90 := by decide
  exact this q hm

/-- `testq %r, %r; jne`: taken, the register is not zero. -/
theorem test_ne [Kraken.Labels] {env : Env} {j : Nat}
    (h : SBool.eval env (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).not = true) :
    env.vars j ≠ 0 := by
  intro h0
  revert h
  simp only [SBool.eval, Sym.eval, h0]
  decide

/-- `testq %r, %r; jne`: not taken, the register is zero. -/
theorem test_eq [Kraken.Labels] {env : Env} {j : Nat}
    (h : SBool.eval env (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).not = false) :
    env.vars j = 0 := by
  revert h
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low, ext, BitVec.and_self,
    Bool.not_eq_false', beq_iff_eq]
  intro h
  have := congrArg (BitVec.setWidth 64) h
  simpa using this

/-- **A born region's range** is outer memory or was not data memory at the entry. -/
theorem born_lim [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H c P g st rel) {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q ↦ c.born.contains q.1 && decide (q.2.2 ≤ sizeAt c.toCut q.1)) = true)
    {d : MachineData} {a : BitVec 64} (h : InLim (c.envAt k g d) l a) : Out a ∨ Unm m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hq'
  replace hb : (c.regions g)[q.1]? = some (b, sz) := hb
  have hsz := sizeAt_of hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  rcases hA.born q.1 hq'.1 b sz hb i hi with h | h
  · exact .inl h
  · exact .inr (by unfold Unm; rw [h]; rfl)

/-- **A word of a region, known**: at `c` (no aliases), the machine is at `c` with the 8 bytes at
`o` of region `r` known as a new ghost `j`. -/
theorem At2.know [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H c P g st rel) {j r o : Nat} {b : BitVec 64} {n : Nat} (hj : 18 ≤ j)
    (hrs : ∀ p ∈ c.rs, p.1 ≠ j) (hS : stFree (some j) c.S = true) (hal : c.aliases = [])
    (hH : ∀ x a, H (setG g j x) a ↔ H g a) (hb : (c.regions g)[r]? = some (b, n))
    (hon : o + 8 ≤ n) (hP : ∀ x, P (setG g j x) st.data) :
    ∃ g', At2 k m0 fsz Out H { c with words := c.words ++ [⟨r, o, 8, .var j⟩] } P g' st rel ∧
      ∀ i, i ≠ j → g' i = g i := by
  have h1 := hA.update (x := word st.data.dmem (b + BitVec.ofNat 64 o)) hj hrs hS (hH _) (hP _)
  have hbase : (({ c with words := c.words ++ [⟨r, o, 8, .var j⟩] } : Cut2).envAt k
      (setG g j (word st.data.dmem (b + BitVec.ofNat 64 o))) st.data).base r = b := by
    refine Env.base_eq (n := n) ?_
    show (c.regions _)[r]? = _
    rw [regions_setG hrs]; exact hb
  refine ⟨_, ⟨h1.pc, h1.fixed, h1.wf, { h1.m with known := fun w hw i hi => ?_, aliases := ?_ },
    h1.kept, h1.frame, h1.outer, h1.born, h1.p⟩, fun i hi => setG_ne hi⟩
  · intro x r' o' h
    simp only [Cut2.S, hal] at h
    exact absurd h (by simp [init])
  · rcases List.mem_append.mp hw with hw | hw
    · exact h1.m.known w hw i hi
    · rw [List.mem_singleton] at hw
      subst hw
      show st.data.dmem.get? (_ + BitVec.ofNat 64 (o + i)) = some (byteOf ((Sym.var j).eval _) i)
      rw [hbase, BitVec.ofNat_add, ← BitVec.add_assoc]
      show _ = some (byteOf (setG g j _ j) i)
      rw [setG_eq]
      exact get?_of_word (fun t ht => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hA.wf.mapped r b n hb (o + t) (by omega)) hi

/-- Three times a value, times eight. -/
theorem slot24 (x : BitVec 64) (cj : Nat) (hx : x = BitVec.ofNat 64 cj) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8) = BitVec.ofNat 64 (24 * cj) := by
  subst hx
  show (BitVec.ofNat 64 cj + BitVec.ofNat 64 cj * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **From `psh` to the store**: the slot `cj` a region, inside `bytecode.blocks`' buffer. -/
theorem psh_step (hp : Placed code r.k) (hr : r.Ok rt S) (hS : fsz ≤ S) {cj : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S pshK (PPsh rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', r.At S pu (PPu rt r cj) g' st') st := by
  obtain ⟨es, hv⟩ := hA.p
  have hv0 := hv
  obtain ⟨⟨⟨-, -, -, -, -, -, h64, h66, -, -, -, hrt⟩, hcj, -, -⟩, -, -, -, -, -⟩ := hv0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wPsh ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, hA.next (B := pu) hm hpc (σ := [(90, pushS)])
      (p := 11) (lim := [(0, 0, fsz)]) (by decide +kernel) ?_ ?_ (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ⟨?_, ?_⟩⟩, trivial⟩
  all_goals
    have hg : ∀ j, j ≠ 90 → gOf [(90, pushS)] (pshK.envAt r.k g st.data) j = g j := fun j hj =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hj])
    have h90 : gOf [(90, pushS)] (pshK.envAt r.k g st.data) 90 = g 65 + BitVec.ofNat 64 (24 * cj) := by
      rw [gOf_some (show ([(90, pushS)] : List (Nat × Sym)).lookup 90 = some pushS from rfl)]
      change BinOp.apply .add .W64 (g 65) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 66)
        (BinOp.apply .mul .W64 (g 66) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [slot24 _ cj h66]
      rfl
  · -- the slot: a region inside `bytecode.blocks`' buffer
    have hnb : nBlk r.prog.length ≠ 0 := by omega
    have hx : (g 65, 24 * nBlk r.prog.length) ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
          (es.flatMap valBlock ++ vecBlock 32 es.length (g 73).toNat) := by
      have := mem_vecBlock (size := 24) (ptr := (g 65).toNat) hnb
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ this))
    refine fresh_blk hr.2 hS hA (by decide +kernel) (by decide) (by decide) (fun j hj => ?_) hrt hx
      (o := 24 * cj) (n := 24) (by omega) (by decide) ?_ (hm.kept_ro hA.wf)
    · rw [Cut.regions_get, Cut.regions_get]
      have hl : pu.rs[j]? = pshK.rs[j]? := by revert j; decide
      rw [hl]
      cases hq : pshK.rs[j]? with
      | none => rfl
      | some q =>
        have : q.1 ≠ 90 := psh_rs_ghost j q hq
        simp only [Option.map_some, hg q.1 this]
    · show some (gOf [(90, pushS)] (pshK.envAt r.k g st.data) 90, 24) = _
      rw [h90]
  · -- the alias: the slot's address
    intro q hq
    simp only [pu, pu0, mk, List.mem_singleton] at hq
    subst hq
    show pushS.eval _ = _ + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      Env.base_eq (env := pu.envAt r.k _ st'.data) (b := gOf [(90, pushS)] (pshK.envAt r.k g st.data) 90)
        (n := 24) rfl]
    rw [gOf_some (show ([(90, pushS)] : List (Nat × Sym)).lookup 90 = some pushS from rfl)]
    change BinOp.apply .add .W64 (gOf [(90, pushS)] (pshK.envAt r.k g st.data) 65)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (gOf [(90, pushS)] (pshK.envAt r.k g st.data) 66)
        (BinOp.apply .mul .W64 (gOf [(90, pushS)] (pshK.envAt r.k g st.data) 66) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8)) = BinOp.apply .add .W64 (g 65)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 66)
        (BinOp.apply .mul .W64 (g 66) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))
    rw [hg 65 (by decide), hg 66 (by decide)]
  · -- `psh`'s facts, the frame written
    refine ⟨es, vecG_ghosts (fun j hj => hg j (by revert j; decide)) (vecG_stack hr hv
      (hm.sameOutside_within hA.wf (by decide +kernel)) (hm.kept_ro hA.wf) hm.df
      fun a ha => lim0_scratch hr.2 hS hA rfl ha)⟩
  · rw [h90, hg 65 (by decide)]

/-- **The store's words** (the `Vec`'s capacity, buffer and length into slot `cj`): `bytecode.blocks`
one longer. -/
theorem pu_blkG (hr : r.Ok rt S) (hS : fsz ≤ S) {cj : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S pu (PPu rt r cj) g st) {S' : SState} {d' : MachineData}
    (hm : Match (pu.envAt r.k g st.data) S' d')
    (hw : writesWithin S' [(0, 0, fsz), (11, 0, 24)] = true)
    (w0 : ∀ t < 8, findWrite 11 (0 + t) S'.mem = some (.var 77, t))
    (w8 : ∀ t < 8, findWrite 11 (8 + t) S'.mem = some (.var 73, t))
    (w16 : ∀ t < 8, findWrite 11 (16 + t) S'.mem = some (.var 77, t))
    {g' : Nat → BitVec 64} (hg : ∀ j ∈ [31, 36, 40, 60, 61, 62, 63, 64, 65], g' j = g j)
    (h66 : g' 66 = BitVec.ofNat 64 (cj + 1)) : BlkG rt r (cj + 1) [] g' d' := by
  obtain ⟨⟨es, hv⟩, h90⟩ := hA.p
  have hv0 := hv
  obtain ⟨-, -, h77, hL, -, -⟩ := hv0
  have hb11 : (pu.envAt r.k g st.data).regions[11]? =
      some (g 65 + BitVec.ofNat 64 (24 * cj), 24) := by
    show (pu.regions g)[11]? = _
    rw [Cut.regions_get, show pu.rs[11]? = some (90, 24) from rfl, Option.map_some, h90]
  have hnw : NoWrap (g 65 + BitVec.ofNat 64 (24 * cj)) 24 := hA.wf.noWrap 11 _ _ hb11
  have hx77 : (g 77).toNat = es.length := by
    rw [h77, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have u0 := usizeAt_of_bytes (d := d'.dmem) (a := g 65 + BitVec.ofNat 64 (24 * cj)) (x := g 77)
    fun t ht => by
      have := word_at hm hb11 (off := 0) (by omega) w0 t ht
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact this
  have u8 := usizeAt_of_bytes (d := d'.dmem) (a := off (g 65 + BitVec.ofNat 64 (24 * cj)) 8)
    (x := g 73) fun t ht => word_at hm hb11 (off := 8) (by omega) w8 t ht
  have u16 := usizeAt_of_bytes (d := d'.dmem) (a := off (g 65 + BitVec.ofNat 64 (24 * cj)) 16)
    (x := g 77) fun t ht => word_at hm hb11 (off := 16) (by omega) w16 t ht
  rw [hx77] at u0 u16
  refine push_blkG hr hv (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) hm.df (fun a ha => ?_)
    u0 u8 u16 hg h66
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl (lim0_scratch hr.2 hS hA rfl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · rw [hb11, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr ((inRange_iff hnw).mpr ⟨by simp only at h1; omega, h2⟩)

omit [Host] in
/-- The words left (ghost `67`) as a number, zero or not. -/
theorem left_cases {cj n : Nat} {g : Nat → BitVec 64} (hn : n < 2 ^ 57)
    (h67 : g 67 = BitVec.ofNat 64 (16 * n - 2 ^ 14 * (cj + 1))) :
    (g 67 = 0 ↔ 16 * n ≤ 2 ^ 14 * (cj + 1)) := by
  rw [h67]
  constructor
  · intro h
    by_contra hc
    have hX : 0 < 16 * n - 2 ^ 14 * (cj + 1) := by omega
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    rw [this] at hX
    simp at hX
  · intro h
    rw [show 16 * n - 2 ^ 14 * (cj + 1) = 0 by omega]
    rfl

/-- **From the store to the next block or `fin`.** -/
theorem pu_step (hp : Placed code r.k) (hr : r.Ok rt S) (hS : fsz ≤ S) {cj : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S pu (PPu rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S chunk (PChunk rt r (cj + 1)) st' ∨
      r.In S fin (PFin rt r) st') st := by
  obtain ⟨⟨es, hv⟩, h90⟩ := hA.p
  have hv0 := hv
  obtain ⟨⟨⟨-, -, hn57, -, -, -, -, h66, -, -, -, -⟩, hcj, h67, h72⟩, -⟩ := hv0
  have hlc := left_cases hn57 h67
  have hinc : ∀ σ : List (Nat × Sym), σ.lookup 66 = some (.bin .add .W64 (.var 66) (.lit 1)) →
      gOf σ (pu.envAt r.k g st.data) 66 = BitVec.ofNat 64 (cj + 1) := fun σ hσ => by
    rw [gOf_some hσ]
    change BinOp.apply .add .W64 (g 66) (BitVec.ofNat 64 1) = _
    rw [h66]
    show BitVec.ofNat 64 cj + BitVec.ofNat 64 1 = _
    rw [← BitVec.ofNat_add]
  have hcov : ∀ {B : Cut2} {σ : List (Nat × Sym)} {d' : MachineData},
      (pu.dirty ++ [(0, 0, fsz)]).all (covered σ [] pu B) = true → ∀ a,
      InLim (pu.envAt r.k g st.data) (pu.dirty ++ [(0, 0, fsz), (11, 0, 24)]) a ∨
        Hp r.σ0 r.m0 g a →
      InLim (B.envAt r.k (gOf σ (pu.envAt r.k g st.data)) d') B.dirty a ∨
        Hp r.σ0 r.m0 (gOf σ (pu.envAt r.k g st.data)) a ∨ Out r.σ0 S r.m0 a := by
    intro B σ d' hc a h
    rcases h with h | h
    · rw [show pu.dirty ++ [(0, 0, fsz), (11, 0, 24)] = (pu.dirty ++ [(0, 0, fsz)]) ++ [(11, 0, 24)]
        by simp, inLim_append] at h
      rcases h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hc h)
      · rcases born_lim hA (by decide +kernel) h with h | h
        · exact .inr (.inr h)
        · exact .inr (.inl (.inr h))
    · exact .inr (.inl h)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wPu ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · simp only [CondsOk, AllOf] at hc
    refine .done _ (.inl ⟨_, hA.next_out (B := chunk) hm hpc
      (σ := [(66, .bin .add .W64 (.var 66) (.lit 1)), (68, .var 72), (70, .var 104)])
      (p := 11) (lim := [(0, 0, fsz), (11, 0, 24)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq) (hcov (by decide +kernel)) ?_⟩)
    have hne : g 67 ≠ 0 := test_ne hc.1
    have hlt : 2 ^ 14 * (cj + 1) < 16 * r.prog.length := by
      by_contra hc'; exact hne (hlc.mpr (by omega))
    refine ⟨pu_blkG hr hS hA hm (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (fun j hj => gOf_none (by revert j; decide)) (hinc _ rfl),
      by unfold nBlk; omega, ?_, ?_⟩
    · rw [gOf_none rfl]; exact h67
    · rw [gOf_some rfl, gOf_none rfl]
      change g 72 = _
      rw [h72, Nat.min_eq_right (by omega)]
      rfl
  · simp only [CondsOk, AllOf] at hc
    have he : g 67 = 0 := test_eq hc.1
    have hle := hlc.mp he
    have hnb : cj + 1 = nBlk r.prog.length := by unfold nBlk at hcj ⊢; omega
    refine .done _ (.inr ⟨_, hA.next_out (B := fin) hm hpc
      (σ := [(66, .bin .add .W64 (.var 66) (.lit 1)), (70, .var 104)])
      (p := 11) (lim := [(0, 0, fsz), (11, 0, 24)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq) (hcov (by decide +kernel)) ?_⟩)
    show BlkG rt r (nBlk r.prog.length) [] _ _
    rw [← hnb]
    exact pu_blkG hr hS hA hm (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (fun j hj => gOf_none (by revert j; decide)) (hinc _ rfl)

/-- **The push** (`PushStep`), the stack at least the frame. -/
theorem push_step (hS : fsz ≤ S) : PushStep rt S := by
  intro r hr cj g st hA
  have hb : (psh.regions g)[0]? = some (g 17, fsz + 8) := rfl
  obtain ⟨g1, hK, hg1⟩ := At2.know (j := 104) (o := slot 24) hA (by decide) (by decide) (by decide +kernel)
    rfl (fun _ _ => Iff.rfl) hb (by decide) fun x => by
      obtain ⟨es, hv⟩ := hA.p
      exact ⟨es, vecG_ghosts (fun i hi => setG_ne (by revert i; decide)) hv⟩
  exact Eventually.bind (psh_step hr.1 hr hS hK) fun _ ⟨_, hB⟩ => pu_step hr.1 hr hS hB

end

end

#guard_axioms push_step

end ProverX64V3Clmul.Shim.ProgramNew.Coll
