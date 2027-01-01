module

public import ProverX64V3Clmul.Whir.Slots.Turns
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Edge
public import ProverX64V3Clmul.KeccakGkr.StepSums.Kit
public import Elf.X64.Sym.Cfg.Acc

/-!
# Jobs that fold into their worker's slot: what every step of their code's proof uses (x86-64)

- `Cx`: a stretch of code that runs beside others, entered at `m0`: the bytes `R` that it only reads, and the bytes `O` that it may write besides its
  stack. `Good`: these sets are data memory, apart from each other and off the stack. `Entry.good`: a claim of a job of tasks is one.
- `Regs`: a cut's regions are the frame, bytes of `R` (the read-only regions), or bytes of `O`, apart from each other. From it a cut is within the
  code's bytes (`Regs.cutIn`), its new regions are sound (`Regs.fresh`), and a leaf's writes stay in them (`Regs.lim`, `leafX`).
- `atCut`: a machine that has a cut's registers and words is at it. `edgeX`: an edge between two cuts.
-/

namespace ProverX64V3Clmul.Whir.Slots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.RowsSums (edgeC edgeR noH)

@[expose] public section

/-- A stretch of code: `m0` its entry (for a claim, with the memory at the stretch's start), `S` bytes of stack, `fsz` of them (with the word that a
call pushes) for the frame, `R` the bytes that it only reads, `O` those that it may write besides its stack. -/
structure Cx where
  m0 : MachineData
  S : Nat
  fsz : Nat
  R : BitVec 64 → Prop
  O : BitVec 64 → Prop

namespace Cx

def Rd (x : Cx) (q : BitVec 64) : Prop := x.R q ∨ x.O q ∨ scratchRet x.m0 x.S q

def Wr (x : Cx) (q : BitVec 64) : Prop := x.O q ∨ scratchRet x.m0 x.S q

/-- The outer memory of the cuts: the claim's own bytes, and the callees' stack. -/
def Out (x : Cx) (q : BitVec 64) : Prop := x.O q ∨ ((rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat + x.fsz < (rspOf x.m0).toNat)

end Cx

/-- **What the stretch finds.** -/
structure Good (x : Cx) : Prop where
  stk : StackOk x.m0 x.S
  al : (rspOf x.m0).toNat % 16 = 8
  room : x.fsz ≤ x.S
  df : x.m0.df = false
  reads : ∀ q, x.R q → (x.m0.dmem.get? q).isSome ∧ ¬ scratchRet x.m0 x.S q ∧ ¬ x.O q
  owns : ∀ q, x.O q → (x.m0.dmem.get? q).isSome ∧ ¬ scratchRet x.m0 x.S q

/-- The bytes from `a` on are ones that the claim reads. -/
def Obj (x : Cx) (a : BitVec 64) (m : Nat) : Prop := NoWrap a m ∧ 0 < m ∧ ∀ i < m, x.R (a + BitVec.ofNat 64 i)

/-- The bytes from `a` on are the claim's own. -/
def WObj (x : Cx) (a : BitVec 64) (m : Nat) : Prop := NoWrap a m ∧ 0 < m ∧ ∀ i < m, x.O (a + BitVec.ofNat 64 i)

/-- The check of a cut's regions: the frame, then read-only ones of `ros` and new ones of `wos`. -/
def regsC (fsz : Nat) (A : Cut2) (ros wos : List (Nat × Nat)) : Bool :=
  decide (A.rs[0]? = some (17, fsz + 8)) && decide (0 ∉ A.ro) && decide (0 ∉ A.born) &&
    (List.range A.rs.length).all fun r ↦ r == 0 || (match A.rs[r]? with
      | some p => (decide (r ∈ A.ro) && decide (r ∉ A.born) && decide (p ∈ ros)) || (decide (r ∉ A.ro) && decide (r ∈ A.born) && decide (p ∈ wos) &&
          (List.range A.rs.length).all fun r' ↦ r' == r || decide (A.rs[r']? ≠ some p))
      | none => false)

/-- **A cut's regions** at the ghosts `g`. -/
structure Regs (x : Cx) (A : Cut2) (g : Nat → BitVec 64) : Prop where
  fr : A.rs[0]? = some (17, x.fsz + 8)
  ro0 : 0 ∉ A.ro
  born0 : 0 ∉ A.born
  born : ∀ r v m, 0 < r → A.rs[r]? = some (v, m) → (r ∈ A.born ↔ r ∉ A.ro)
  ro : ∀ r v m, 0 < r → A.rs[r]? = some (v, m) → r ∈ A.ro → Obj x (g v) m
  own : ∀ r v m, 0 < r → A.rs[r]? = some (v, m) → r ∉ A.ro → WObj x (g v) m
  apart : ∀ r v m r' v' m', 0 < r → 0 < r' → r ≠ r' → A.rs[r]? = some (v, m) → A.rs[r']? = some (v', m') → r ∉ A.ro → r' ∉ A.ro →
    Apart (g v) m (g v') m'

/-- Memory as at the entry but on the claim's stack and its own bytes. -/
def Keep (x : Cx) (d : MachineData) : Prop := d.df = false ∧ SameOutside x.m0.dmem d.dmem fun q ↦ scratch x.m0 x.S q ∨ x.O q

end

public section

variable {x : Cx}

theorem Regs.of {A : Cut2} {ros wos : List (Nat × Nat)} (h : regsC x.fsz A ros wos = true) {g : Nat → BitVec 64}
    (hr : ∀ p ∈ ros, Obj x (g p.1) p.2) (hw : ∀ p ∈ wos, WObj x (g p.1) p.2)
    (ha : ∀ p ∈ wos, ∀ p' ∈ wos, p ≠ p' → Apart (g p.1) p.2 (g p'.1) p'.2) : Regs x A g := by
  unfold regsC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have key : ∀ r v m, 0 < r → A.rs[r]? = some (v, m) → (r ∈ A.ro ∧ r ∉ A.born ∧ (v, m) ∈ ros) ∨ (r ∉ A.ro ∧ r ∈ A.born ∧ (v, m) ∈ wos ∧
      ∀ r' < A.rs.length, r' = r ∨ A.rs[r']? ≠ some (v, m)) := fun r v m h0 hr ↦ by
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    have := (h4 r hlt).resolve_left (by omega)
    rw [hr] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at this
    rcases this with ⟨⟨a, b⟩, c⟩ | ⟨⟨⟨a, b⟩, c⟩, d⟩
    · exact .inl ⟨a, b, c⟩
    · exact .inr ⟨a, b, c, d⟩
  refine ⟨h1, h2, h3, fun r v m h0 hr ↦ ?_, fun r v m h0 hrs hro ↦ ?_, fun r v m h0 hrs hro ↦ ?_, fun r v m r' v' m' h0 h0' hne hr hr' hro hro' ↦ ?_⟩
  · rcases key r v m h0 hr with h | h
    · simp [h.1, h.2.1]
    · simp [h.1, h.2.1]
  · exact hr _ ((key r v m h0 hrs).resolve_right fun h ↦ h.1 hro).2.2
  · exact hw _ ((key r v m h0 hrs).resolve_left fun h ↦ hro h.1).2.2.1
  · have k1 := (key r v m h0 hr).resolve_left fun h ↦ hro h.1
    have k2 := (key r' v' m' h0' hr').resolve_left fun h ↦ hro' h.1
    refine ha _ k1.2.2.1 _ k2.2.2.1 fun e ↦ ?_
    rcases k1.2.2.2 r' (List.getElem?_eq_some_iff.mp hr').1 with h | h
    · exact hne h.symm
    · exact h (hr'.trans (congrArg some e.symm))

theorem Good.rsp (h : Good x) : x.S ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := ⟨h.stk.1, h.stk.2.1⟩

theorem Good.scr (h : Good x) (q : BitVec 64) :
    scratch x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat := KeccakGkr.scratch_iff h.rsp.1

theorem Good.scrR (h : Good x) (q : BitVec 64) :
    scratchRet x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat + 8 := KeccakGkr.scratchRet_iff h.rsp.1 h.rsp.2

/-- The frame's base. -/
theorem Good.fb (h : Good x) {g : Nat → BitVec 64} (hf : Fixed x.m0 x.fsz g) : (g 17).toNat + x.fsz = (rspOf x.m0).toNat := by
  have hb := congrArg BitVec.toNat hf.base
  have hr := h.room; have h1 := h.rsp
  have hd : x.fsz < 2 ^ 64 := by have := (rspOf x.m0).isLt; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] at hb
  have := (g 17).isLt
  omega

theorem Good.frameB (h : Good x) {g : Nat → BitVec 64} (hf : Fixed x.m0 x.fsz g) {i : Nat} (hi : i < x.fsz + 8) :
    scratchRet x.m0 x.S (g 17 + BitVec.ofNat 64 i) ∧ (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i := by
  have hb := h.fb hf; have hr := h.room; have h1 := h.rsp
  have e := StepSums.toNat_off (a := g 17) (n := x.fsz + 8) (by unfold NoWrap; omega) hi
  exact ⟨(h.scrR _).2 (by rw [e]; omega), e⟩

theorem Good.read (h : Good x) (q : BitVec 64) (hq : x.R q) : (x.m0.dmem.get? q).isSome ∧ ¬ scratchRet x.m0 x.S q :=
  ⟨(h.reads q hq).1, (h.reads q hq).2.1⟩

theorem Good.own (h : Good x) (q : BitVec 64) (hq : x.O q) : (x.m0.dmem.get? q).isSome ∧ ¬ scratchRet x.m0 x.S q ∧ ¬ x.R q :=
  ⟨(h.owns q hq).1, (h.owns q hq).2, fun hr ↦ (h.reads q hr).2.2 hq⟩

/-- What the claim reads is as at the entry. -/
theorem Keep.read (h : Good x) {d : MachineData} (hK : Keep x d) {q : BitVec 64} (hq : x.R q) : d.dmem.get? q = x.m0.dmem.get? q :=
  hK.2 q fun hn ↦ hn.elim (fun hs ↦ (h.read q hq).2 (BarFix.toRet hs)) fun ho ↦ (h.own q ho).2.2 hq

namespace Regs

variable {A : Cut2} {g : Nat → BitVec 64}

/-- A region of the cut. -/
theorem get (hR : Regs x A g) {r : Nat} {b : BitVec 64} {m : Nat} (hb : (A.regions g)[r]? = some (b, m)) :
    (r = 0 ∧ b = g 17 ∧ m = x.fsz + 8) ∨ (0 < r ∧ r ∈ A.ro ∧ r ∉ A.born ∧ Obj x b m) ∨ (0 < r ∧ r ∉ A.ro ∧ r ∈ A.born ∧ WObj x b m) := by
  rw [Cut.regions_get] at hb
  obtain ⟨⟨v, m'⟩, hq, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases Nat.eq_zero_or_pos r with rfl | h0
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hR.fr.symm.trans hq))
    exact .inl ⟨rfl, rfl, rfl⟩
  · by_cases hro : r ∈ A.ro
    · exact .inr (.inl ⟨h0, hro, fun hb ↦ (hR.born r _ _ h0 hq).1 hb hro, hR.ro r _ _ h0 hq hro⟩)
    · exact .inr (.inr ⟨h0, hro, (hR.born r _ _ h0 hq).2 hro, hR.own r _ _ h0 hq hro⟩)

/-- **The cut is within the claim's bytes.** -/
theorem cutIn (hR : Regs x A g) (h : Good x) (hf : Fixed x.m0 x.fsz g) : A.In x.Rd x.Wr g := by
  intro r b m hb i hi
  rcases hR.get hb with ⟨rfl, rfl, rfl⟩ | ⟨h0, hro, -, hO⟩ | ⟨h0, hro, -, hO⟩
  · have := (h.frameB hf hi).1
    exact ⟨.inr (.inr this), fun _ ↦ .inr this⟩
  · exact ⟨.inl (hO.2.2 i hi), fun hn ↦ absurd hro hn⟩
  · exact ⟨.inr (.inl (hO.2.2 i hi)), fun _ ↦ .inl (hO.2.2 i hi)⟩

/-- Two regions, one of them written, are apart. -/
theorem apart' (hR : Regs x A g) (h : Good x) (hf : Fixed x.m0 x.fsz g) {r r' : Nat} {b b' : BitVec 64} {m m' : Nat} (hne : r ≠ r')
    (hb : (A.regions g)[r]? = some (b, m)) (hb' : (A.regions g)[r']? = some (b', m')) (hro : r ∉ A.ro ∨ r' ∉ A.ro) : Apart b m b' m' := by
  have o1 : ∀ {b : BitVec 64} {m : Nat}, Obj x b m → 0 < m := fun h ↦ h.2.1
  have fz : 0 < x.fsz + 8 := by omega
  have fO : ∀ {b : BitVec 64} {m : Nat}, Obj x b m → ∀ i < x.fsz + 8, ∀ j < m, g 17 + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j :=
    fun hO i hi j hj e ↦ (h.read _ (hO.2.2 j hj)).2 (e ▸ (h.frameB hf hi).1)
  have fW : ∀ {b : BitVec 64} {m : Nat}, WObj x b m → ∀ i < x.fsz + 8, ∀ j < m, g 17 + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j :=
    fun hO i hi j hj e ↦ (h.own _ (hO.2.2 j hj)).2.1 (e ▸ (h.frameB hf hi).1)
  have OW : ∀ {b : BitVec 64} {m : Nat} {b' : BitVec 64} {m' : Nat}, Obj x b m → WObj x b' m' →
      ∀ i < m, ∀ j < m', b + BitVec.ofNat 64 i ≠ b' + BitVec.ofNat 64 j := fun hO hW i hi j hj e ↦ by
    have h1 := hO.2.2 i hi
    rw [e] at h1
    exact (h.own _ (hW.2.2 j hj)).2.2 h1
  rcases hR.get hb with ⟨rfl, rfl, rfl⟩ | ⟨h0, hr, -, hO⟩ | ⟨h0, hr, -, hO⟩ <;>
    rcases hR.get hb' with ⟨rfl, rfl, rfl⟩ | ⟨h0', hr', -, hO'⟩ | ⟨h0', hr', -, hO'⟩
  · exact absurd rfl hne
  · exact StepSums.apart_of fz hO'.2.1 (fO hO')
  · exact StepSums.apart_of fz hO'.2.1 (fW hO')
  · exact StepSums.apart_of hO.2.1 fz fun i hi j hj e ↦ fO hO j hj i hi e.symm
  · exact absurd hro (by simp [hr, hr'])
  · exact StepSums.apart_of hO.2.1 hO'.2.1 (OW hO hO')
  · exact StepSums.apart_of hO.2.1 fz fun i hi j hj e ↦ fW hO j hj i hi e.symm
  · exact StepSums.apart_of hO.2.1 hO'.2.1 fun i hi j hj e ↦ OW hO' hO j hj i hi e.symm
  · rw [Cut.regions_get] at hb hb'
    obtain ⟨⟨v, q⟩, h1, he⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨⟨v', q'⟩, h2, he'⟩ := Option.map_eq_some_iff.mp hb'
    simp only [Prod.mk.injEq] at he he'
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl⟩ := he'
    exact hR.apart r _ _ r' _ _ h0 h0' hne h1 h2 hr hr'

theorem mapped (hR : Regs x A g) (h : Good x) (hf : Fixed x.m0 x.fsz g) {r : Nat} {b : BitVec 64} {m : Nat}
    (hb : (A.regions g)[r]? = some (b, m)) : NoWrap b m ∧ Mapped x.m0.dmem b m := by
  rcases hR.get hb with ⟨rfl, rfl, rfl⟩ | ⟨-, -, -, hO⟩ | ⟨-, -, -, hO⟩
  · have h1 := h.fb hf; have h2 := h.rsp
    refine ⟨by unfold NoWrap; omega, fun i hi ↦ ?_⟩
    have hs := (h.frameB hf hi).1
    exact LocalJob.mapped_at h.stk.2.2 hs
  · exact ⟨hO.1, fun i hi ↦ (h.read _ (hO.2.2 i hi)).1⟩
  · exact ⟨hO.1, fun i hi ↦ (h.own _ (hO.2.2 i hi)).1⟩

/-- The regions are not in the outer memory, but the new ones, which are the claim's own bytes. -/
theorem outer (hR : Regs x A g) (h : Good x) (hf : Fixed x.m0 x.fsz g) {r : Nat} {b : BitVec 64} {m : Nat}
    (hb : (A.regions g)[r]? = some (b, m)) :
    (r ∉ A.born → ∀ i < m, ¬ x.Out (b + BitVec.ofNat 64 i)) ∧ (r ∈ A.born → ∀ i < m, x.Out (b + BitVec.ofNat 64 i)) := by
  rcases hR.get hb with ⟨rfl, rfl, rfl⟩ | ⟨-, -, hbo, hO⟩ | ⟨-, -, hbo, hO⟩
  · refine ⟨fun _ i hi ho ↦ ?_, fun hn ↦ absurd hn hR.born0⟩
    have h1 := h.frameB hf hi; have h2 := h.fb hf
    rcases ho with ho | ho
    · exact (h.own _ ho).2.1 h1.1
    · omega
  · refine ⟨fun _ i hi ho ↦ ?_, fun hn ↦ absurd hn hbo⟩
    rcases ho with ho | ho
    · exact (h.own _ ho).2.2 (hO.2.2 i hi)
    · exact (h.read _ (hO.2.2 i hi)).2 ((h.scrR _).2 ⟨ho.1, by omega⟩)
  · exact ⟨fun hn ↦ absurd hbo hn, fun _ i hi ↦ .inl (hO.2.2 i hi)⟩

/-- **The cut's regions are sound new ones.** -/
theorem fresh (hR : Regs x A g) (h : Good x) (hf : Fixed x.m0 x.fsz g) {d : MachineData} (hk : Kept x.m0.dmem d.dmem) (p : Nat) :
    Fresh2 x.m0 d x.Out A g p := fun _ _ _ _ hb ↦
  have hm := hR.mapped h hf hb
  have ho := hR.outer h hf hb
  ⟨fun i hi ↦ hk _ (hm.2 i hi), hm.1, fun _ _ _ hne hb2 hor ↦ hR.apart' h hf hne.symm hb hb2 hor, ho.1, fun hr i hi ↦ .inl (ho.2 hr i hi)⟩

/-- **A leaf's writes** are in the frame, below the return address, or in the new regions. -/
theorem lim (hR : Regs x A g) (h : Good x) (hf : Fixed x.m0 x.fsz g) {k : Nat} [Host] {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ x.fsz) ∨ (0 < q.1 ∧ q.1 ∉ A.ro ∧ ∀ v m, A.rs[q.1]? = some (v, m) → q.2.2 ≤ m)) {a : BitVec 64}
    (ha : InLim (A.envAt k g d) lim a) : scratch x.m0 x.S a ∨ x.O a := by
  obtain ⟨q, hq, b, sz, hr, h1, h2⟩ := ha
  have hr : (A.regions g)[q.1]? = some (b, sz) := hr
  rcases hl q hq with ⟨h0, hle⟩ | ⟨h0, hro, hle⟩
  · rcases hR.get hr with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · have h3 := h.fb hf; have h4 := h.room
      exact .inl ((h.scr a).2 (by omega))
    · omega
    · omega
  · have hsz : q.2.2 ≤ sz := by
      rw [Cut.regions_get] at hr
      obtain ⟨⟨v, m⟩, hq', he⟩ := Option.map_eq_some_iff.mp hr
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact hle v m hq'
    rcases hR.get hr with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, hO⟩
    · omega
    · exact absurd h hro
    · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (n := sz) (a := a) (by omega) (by omega)
      exact .inr (hO.2.2 i hi)

/-- The cut's environment is well formed over the entry's memory. -/
theorem wf (hR : Regs x A g) (h : Good x) (hf : Fixed x.m0 x.fsz g) (ret : BitVec 64) : (A.env g x.m0 ret).WFRo :=
  ⟨fun _ _ _ hr ↦ (hR.mapped h hf hr).1, fun _ _ _ hr ↦ (hR.mapped h hf hr).2, fun _ _ _ _ _ _ hn hne hr hr' ↦
    hR.apart' h hf hne hr hr' (.inl hn)⟩

end Regs

end

public section

variable [Host] {x : Cx} {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **At a cut over the entry's memory.** -/
theorem atCut (h : Good x) (hf : Fixed x.m0 x.fsz g) (hR : Regs x A g) (hd : st.data.dmem = x.m0.dmem)
    (hpc : st.pc = Host.addrOf (k + A.i)) (hm : Match (A.envAt k g st.data) A.S st.data) (hP : P g st.data) :
    At2 k x.m0 x.fsz x.Out noH A P g st := by
  have hwf := hR.wf h hf (Host.addrOf (k + A.ret)).toBitVec
  refine ⟨hpc, hf, ⟨hwf.noWrap, fun _ _ _ hr i hi ↦ ?_, hwf.disjointOf⟩, hm, by rw [hd]; exact Kept.refl _, by rw [hd]; exact SameOutside.refl _ _,
    fun r b m hr hb ↦ (hR.outer h hf hr).1 hb, fun r hb b m hr i hi ↦ .inl ((hR.outer h hf hr).2 hb i hi), hP⟩
  show (st.data.dmem.get? _).isSome
  rw [hd]
  exact hwf.mapped _ _ _ hr i hi

/-- The check of a leaf's writes: in `lf`'s ranges of the frame, or in the new regions. -/
@[expose] def limC (fsz : Nat) (A : Cut2) (lim lf : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (decide (q.1 = 0) && decide (q.2.2 ≤ fsz) && decide (q ∈ lf)) ||
    (decide (0 < q.1) && decide (q.1 ∉ A.ro) && decide (q.2.2 ≤ sizeAt A.toCut q.1))

omit [Host] in
theorem limC_spec {lim lf : List (Nat × Nat × Nat)} (h : limC x.fsz A lim lf = true) : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ x.fsz ∧ q ∈ lf) ∨
    (0 < q.1 ∧ q.1 ∉ A.ro ∧ ∀ v m, A.rs[q.1]? = some (v, m) → q.2.2 ≤ m) := fun q hq ↦ by
  have := List.all_eq_true.mp h q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  rcases this with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩
  · exact .inl ⟨a, b, c⟩
  · refine .inr ⟨a, b, fun v m hv ↦ ?_⟩
    unfold sizeAt at c
    rw [hv] at c
    exact c

/-- **Where a leaf writes**: the claim's stack, or a new region. -/
theorem Regs.lim1 (hR : Regs x A g) (h : Good x) (hf : Fixed x.m0 x.fsz g) {d : MachineData} {lim lf : List (Nat × Nat × Nat)}
    (hl : limC x.fsz A lim lf = true) {a : BitVec 64} (ha : InLim (A.envAt k g d) lim a) :
    scratch x.m0 x.S a ∨ ∃ q ∈ lim, 0 < q.1 ∧ ∃ v m, A.rs[q.1]? = some (v, m) ∧ InRange (g v) m a := by
  obtain ⟨q, hq, b, sz, hr, h1, h2⟩ := ha
  have hr : (A.regions g)[q.1]? = some (b, sz) := hr
  rcases limC_spec hl q hq with ⟨h0, hle, -⟩ | ⟨h0, -, hle⟩
  · refine .inl ?_
    rcases hR.get hr with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · have h3 := h.fb hf; have h4 := h.room
      exact (h.scr a).2 (by omega)
    · omega
    · omega
  · rw [Cut.regions_get] at hr
    obtain ⟨⟨v, m⟩, hq', he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine .inr ⟨q, hq, h0, v, m, hq', ?_⟩
    have := hle v m hq'
    unfold InRange
    bv_omega

omit [Host] in
theorem edgeC_low [Kraken.Labels] {σ : List (Nat × Sym)} {B : Cut2} {p : Nat} {S : SState} {lim lim' : List (Nat × Nat × Nat)}
    {new : List (Sym × Nat × Int)} (h : edgeC σ A B p S lim lim' new = true) : writesWithin S lim = true ∧ σ.all (fun q ↦ Nat.ble 18 q.1) = true := by
  unfold edgeC edgeOkF at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.2⟩

/-- **What a leaf changes.** -/
theorem leafX (h : Good x) (hA : At2 k x.m0 x.fsz x.Out noH A P g st) (hR : Regs x A g) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {lim lf : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : limC x.fsz A lim lf = true) : (Keep x st.data → Keep x st1.data) ∧ SameOutside st.data.dmem st1.data.dmem
      (fun a ↦ scratch x.m0 x.S a ∨ ∃ q ∈ lim, 0 < q.1 ∧ ∃ v m, A.rs[q.1]? = some (v, m) ∧ InRange (g v) m a) := by
  have hs := hm.sameOutside_within hA.wf hw
  refine ⟨fun hK ↦ ⟨hm.df.trans hK.1, fun q hq ↦ (hs q fun ha ↦ hq ?_).trans (hK.2 q hq)⟩, fun q hq ↦ hs q fun ha ↦ hq (hR.lim1 h hA.fixed hl ha)⟩
  exact hR.lim h hA.fixed (fun q hq ↦ (limC_spec hl q hq).imp (fun h ↦ ⟨h.1, h.2.1⟩) id) ha

/-- **An edge** between cuts whose regions are sound. -/
theorem edgeX (h : Good x) {B : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k x.m0 x.fsz x.Out noH A P g st) (hR : Regs x A g)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim lf : List (Nat × Nat × Nat)} {new : List (Sym × Nat × Int)} (hok : edgeC σ A B p S lim lf new = true)
    (hl : limC x.fsz A lim lf = true) (hR' : Regs x B (gOf σ (A.envAt k g st.data)))
    (hal : ∀ q ∈ new, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st1.data) :
    At2 k x.m0 x.fsz x.Out noH B P' (gOf σ (A.envAt k g st.data)) st1 := by
  have hf' : Fixed x.m0 x.fsz (gOf σ (A.envAt k g st.data)) :=
    hA.fixed.of_low fun j hj ↦ by simp only [gOf, fixed_sv (by simpa using (edgeC_low hok).2) hj]; rfl
  refine edgeR hA hm hpc hok (fun a ha ↦ ?_) (hR'.fresh h hf' (hA.kept.trans (hm.kept_ro hA.wf)) p) hal hP
  obtain ⟨q, hq, b, sz, hr, h1, h2⟩ := ha
  rcases limC_spec hl q hq with ⟨-, -, hq'⟩ | ⟨h0, hro, hle⟩
  · exact .inl ⟨q, hq', b, sz, hr, h1, h2⟩
  · refine .inr (.inl ?_)
    have hr' : (A.regions g)[q.1]? = some (b, sz) := hr
    rcases hR.get hr' with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, hO⟩
    · omega
    · exact absurd h hro
    · have : q.2.2 ≤ sz := by
        rw [Cut.regions_get] at hr'
        obtain ⟨⟨v, m⟩, hq', he⟩ := Option.map_eq_some_iff.mp hr'
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact hle v m hq'
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (n := sz) (a := a) (by omega) (by omega)
      exact hO.2.2 i hi

/-! ## A claim of a job of tasks -/

section
variable {J : SlotTasks} {S T n fsz : Nat} {B : BitVec 64 → Prop} {e : DataMem} {data tb : BitVec 64} {c : Claim} {m : MachineData}

/-- The claim `c` as a stretch of code. -/
@[expose] def ofClaim (J : SlotTasks) (S fsz : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) : Cx :=
  ⟨m, S, fsz, fun q ↦ J.R q ∨ Num tb q ∨ HeapGot q, J.W c⟩

theorem ofClaim_rd (q : BitVec 64) : (ofClaim J S fsz tb c m).Rd q ↔ Rd J S tb c m q := by
  show ((J.R q ∨ Num tb q ∨ HeapGot q) ∨ J.W c q ∨ scratchRet m S q) ↔ J.R q ∨ J.W c q ∨ scratchRet m S q ∨ Num tb q ∨ HeapGot q
  constructor
  · rintro ((h | h | h) | h | h) <;> simp [h]
  · rintro (h | h | h | h | h) <;> simp [h]

theorem ofClaim_wr (q : BitVec 64) : (ofClaim J S fsz tb c m).Wr q ↔ Wr J S c m q := Iff.rfl

/-- **A claim's entry is a stretch's start.** -/
theorem Entry.good (h : Entry J S T n B e data tb c m) (ok : J.Ok T n B e) (hf : fsz ≤ S) : Good (ofClaim J S fsz tb c m) where
  stk := h.stack
  al := h.align
  room := hf
  df := h.df
  reads q hq := by
    have own : J.W c q → (J.R q → False) ∧ (HeapGot q → False) := fun hw ↦ by
      rcases hw with hw | ⟨t, ht, hw⟩
      · exact ⟨fun hr ↦ (ok.reads q hr).2.1 _ h.claim.2.2 hw, fun hg ↦ (ok.got q hg).1 _ h.claim.2.2 hw⟩
      · have htn : t < n := by have := (SlotTasks.mem_tasks.1 ht).2; have := h.claim.2.1; omega
        exact ⟨fun hr ↦ (ok.reads q hr).2.2 t htn hw, fun hg ↦ (ok.got q hg).2 t htn hw⟩
    rcases hq with hq | hq | hq
    · exact ⟨h.mapped q (.inl hq), fun hs ↦ (h.off q hs).1 (ok.reads q hq).1, fun hw ↦ (own hw).1 hq⟩
    · exact ⟨BarFix.mapped h.num.word.1 hq, h.num.stack q hq, fun hw ↦ h.num.job q hq (ok.bytes h.claim (.inr hw))⟩
    · refine ⟨?_, h.gotOff hq, fun hw ↦ (own hw).2 hq⟩
      obtain ⟨l, hl, hne, hr⟩ := hq
      exact BarFix.mapped (h.got l hl hne).1.1 hr
  owns q hq := ⟨h.mapped q (.inr hq), fun hs ↦ (h.off q hs).1 (ok.bytes h.claim (.inr hq))⟩

end

end

end ProverX64V3Clmul.Whir.Slots
