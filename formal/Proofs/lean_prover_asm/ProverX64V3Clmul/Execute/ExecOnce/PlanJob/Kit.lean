module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCallees
public import ProverAsm.Runtime.AllocWalk
public import ProverAsm.Runtime.X64.AllocCut
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The cuts of a function that runs in a claim and allocates (x86-64)

`Fun`: a call of such a function: its frame, its callees' stack below it, the bytes `R` and `W` that it uses, and the regions that
all its cuts past the entry have (`rs`, their places `bl`, the read-only ones `ro`).

`Fun.At cur B P g st`: the machine is at the cut `B` while the function holds the blocks `cur`. The cut's frame part says nothing
(its heap part is every byte): what a step leaves is a fact of the step, and `P` carries it. It has also that the cut's regions are
the function's own bytes or in its blocks (`Cut.In`), so a walk from it is a run inside a segment (`At.walk`).

- `At.next`: a leaf at the next cut. Its new regions are windows (`Win`): clean bytes, or bytes of a block.
- `At.call`: the cut after a call of a function that allocates (`Framed`). `At.quiet`: after a call that writes only the callees' stack.
- `At.exit`: the return.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- **A call of a function with a frame of `F` bytes** (its return slot for its callees among them), entered at `m0`, with `S` bytes of
stack for its callees, its bytes `R` and `W`; `rs` the ghosts and sizes of the regions that its cuts have, at `bl`, of which `ro` are
read only. -/
structure Fun where
  S : Nat
  F : Nat
  R : BitVec 64 → Prop
  W : BitVec 64 → Prop
  m0 : MachineData
  rs : List (Nat × Nat)
  ro : List Nat
  bl : List Region

namespace Fun

variable [Kraken.Labels] (x : Fun)

/-- The frame's base. -/
abbrev base : BitVec 64 := rspOf x.m0 - BitVec.ofNat 64 x.F

/-- The function's own bytes. -/
abbrev Own (q : BitVec 64) : Prop := AllocRd (x.S + x.F) x.R x.W x.m0 [] q

/-- Its callees' stack. -/
def Low (q : BitVec 64) : Prop := InRange (rspOf x.m0 - BitVec.ofNat 64 (x.S + x.F)) x.S q

/-- The cuts' outer memory. -/
abbrev Out : BitVec 64 → Prop := AllocOut (x.S + x.F) x.R x.W x.m0 x.Low

/-- **A clean range**: own bytes, data memory at the entry, off the callees' stack. -/
def Clean (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped x.m0.dmem b n ∧ ∀ i < n, x.Own (b + BitVec.ofNat 64 i) ∧ ¬ x.Low (b + BitVec.ofNat 64 i)

/-- **The blocks `cur` in memory `d`**: data memory that does not wrap around, no byte the function's own. -/
def Cur (cur : List Region) (d : DataMem) : Prop :=
  ∀ b ∈ cur, Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ ∀ q, InRange b.1 b.2 q → ¬ x.Own q

/-- The function's facts: its entry (`FnPre`), and its base regions clean, the written ones its own to write. -/
structure Ok (old : List Region) : Prop where
  fn : FnPre (x.S + x.F) x.R x.W old x.m0
  len : x.bl.length = x.rs.length
  size : ∀ (j : Nat) (b : BitVec 64) (n : Nat), x.bl[j]? = some (b, n) → x.Clean b n ∧ 0 < n
  wr : ∀ (j : Nat) (b : BitVec 64) (n : Nat), x.bl[j]? = some (b, n) → j ∉ x.ro →
    ∀ i < n, x.W (b + BitVec.ofNat 64 i) ∨ scratchRet x.m0 (x.S + x.F) (b + BitVec.ofNat 64 i)
  first : ∃ l, x.bl = (x.base, x.F + 8) :: l

/-- The `n` bytes from `b` lie in the block `q`. -/
def Within (b : BitVec 64) (n : Nat) (q : Region) : Prop := q.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ q.1.toNat + q.2

/-- **A window**: the region `r` of the cut `B`, `n` bytes at `b`: clean, apart from the base regions unless both are read only, and
the function's to write if it is written; or bytes of a block, and born. -/
def Win (cur : List Region) (B : Cut2) (r : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  (x.Clean b n ∧ r ∉ B.born ∧ (r ∉ B.ro → ∀ i < n, x.W (b + BitVec.ofNat 64 i)) ∧
      ∀ j b' n', x.bl[j]? = some (b', n') → (r ∉ B.ro ∨ j ∉ x.ro) → Apart b n b' n') ∨
    (r ∈ B.born ∧ ∃ p ∈ cur, Within b n p)

/-- The base regions' ghosts. -/
def Base (g : Nat → BitVec 64) : Prop := x.rs.map (fun p ↦ (g p.1, p.2)) = x.bl

end Fun

section
variable [Host] (x : Fun)

/-- **At the cut `B`**, with the blocks `cur`. -/
structure Fun.At (k : Nat) (cur : List Region) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st : MachineState) : Prop where
  at2 : At2 k x.m0 x.F x.Out (fun _ _ ↦ True) B P g st (allocRel (x.S + x.F) x.R x.W x.m0)
  inn : B.In (AllocRd (x.S + x.F) x.R x.W x.m0 cur) (AllocWr (x.S + x.F) x.W x.m0 cur) g

/-- A step inside a segment, while the function holds `cur`. -/
abbrev Fun.tr (rt : Runtime) (cur : List Region) : MachineState → (MachineState → Prop) → Prop :=
  RunStepIn Host.exe rt.loose (AllocRd (x.S + x.F) x.R x.W x.m0 cur) (AllocWr (x.S + x.F) x.W x.m0 cur)

end

end

public section

theorem at_off {b q : BitVec 64} {n : Nat} (h : InRange b n q) : ∃ i < n, q = b + BitVec.ofNat 64 i :=
  ⟨(q - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

section
variable [Kraken.Labels] {x : Fun} {old cur : List Region} {b : BitVec 64} {n : Nat}

/-- RSP and the frame as numbers. -/
theorem Fun.Ok.rsp (h : x.Ok old) : x.S + x.F ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf x.m0 - BitVec.ofNat 64 (x.S + x.F)).toNat = (rspOf x.m0).toNat - (x.S + x.F) ∧
    x.base.toNat = (rspOf x.m0).toNat - x.F := by
  have h1 := h.fn.stack.1
  have h2 := h.fn.stack.2.1
  have := (rspOf x.m0).isLt
  refine ⟨h1, h2, ?_, ?_⟩ <;> rw [BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega

/-- **A range of `R` or `W` is clean.** -/
theorem clean_own (h : FnPre (x.S + x.F) x.R x.W old x.m0) (hnw : NoWrap b n) (hq : ∀ q, InRange b n q → x.R q ∨ x.W q) :
    x.Clean b n := by
  have key : ∀ i < n, x.R (b + BitVec.ofNat 64 i) ∨ x.W (b + BitVec.ofNat 64 i) := fun i hi ↦ hq _ (inRange_base_add hi)
  refine ⟨hnw, fun i hi ↦ (h.own _ (key i hi)).1, fun i hi ↦ ⟨(key i hi).imp_right .inl, fun hl ↦ (h.own _ (key i hi)).2 ?_⟩⟩
  unfold Fun.Low InRange at hl
  unfold scratchRet InRange
  omega

theorem frame_off (h : FnPre (x.S + x.F) x.R x.W old x.m0) (i : Nat) : x.base + BitVec.ofNat 64 i =
    rspOf x.m0 - BitVec.ofNat 64 (x.S + x.F) + BitVec.ofNat 64 (x.S + i) := by
  have h1 := h.stack.1
  have h2 := h.stack.2.1
  have hlt := (rspOf x.m0).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [Fun.base, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame is on the function's stack. -/
theorem frame_scr (h : FnPre (x.S + x.F) x.R x.W old x.m0) {i : Nat} (hi : i < x.F + 8) :
    scratchRet x.m0 (x.S + x.F) (x.base + BitVec.ofNat 64 i) := by
  have h1 := h.stack.1
  have h2 := h.stack.2.1
  rw [frame_off h i]
  unfold scratchRet InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- **The frame is clean**, with the return address. -/
theorem clean_frame (h : FnPre (x.S + x.F) x.R x.W old x.m0) : x.Clean x.base (x.F + 8) := by
  have h1 := h.stack.1
  have h2 := h.stack.2.1
  have hlt := (rspOf x.m0).isLt
  refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ⟨.inr (.inr (.inl (frame_scr h hi))), fun hl ↦ ?_⟩⟩
  · unfold NoWrap
    simp only [Fun.base, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [frame_off h i]
    exact h.stack.2.2 _ (by omega)
  · rw [frame_off h i] at hl
    unfold Fun.Low InRange at hl
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at hl
    omega

/-- **A GOT slot of the runtime is clean.** -/
theorem clean_got (h : FnPre (x.S + x.F) x.R x.W old x.m0) {l : Label} (hl : l ∈ runtimeSyms) (hne : l ≠ "__tls_get_addr") :
    x.Clean (gotAddr l) 8 := by
  obtain ⟨h1, h2, h3⟩ := h.got l hl hne
  refine ⟨h2, h1.1, fun i hi ↦ ⟨.inr (.inr (.inr (.inl ⟨l, hl, hne, inRange_base_add hi⟩))), fun hs ↦ h3 _ (inRange_base_add hi) ?_⟩⟩
  unfold Fun.Low InRange at hs
  unfold scratchRet InRange
  omega

/-- Bytes that the function owns are none of a block's: two ranges with no common byte are apart. -/
theorem apart_own {b' : BitVec 64} {n' : Nat} (hn : 0 < n) (hn' : 0 < n') (h : ∀ i < n, ¬ x.Own (b + BitVec.ofNat 64 i))
    (h' : ∀ i < n', x.Own (b' + BitVec.ofNat 64 i)) : Apart b n b' n' := by
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn' hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact h i hi (hj' ▸ h' j hj)

omit [Kraken.Labels] in
/-- A byte of a window in a block. -/
theorem Fun.Within.byte {q : Region} (hw : Fun.Within b n q) {i : Nat} (hi : i < n) :
    InRange q.1 q.2 (b + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2⟩ := hw
  unfold InRange
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := q.1.isLt
  have := b.isLt
  omega

theorem Fun.Cur.perm {cur' : List Region} {d : DataMem} (h : x.Cur cur d) (hp : cur.Perm cur') : x.Cur cur' d :=
  fun b hb ↦ h b (hp.mem_iff.mpr hb)

/-- The blocks stay blocks while data memory is kept. -/
theorem Fun.Cur.kept {d d' : DataMem} (h : x.Cur cur d) (hk : Kept d d') : x.Cur cur d' :=
  fun b hb ↦ ⟨fun i hi ↦ hk _ ((h b hb).1 i hi), (h b hb).2⟩

omit [Kraken.Labels] in
/-- A cut's regions are the base ones, then its windows. -/
theorem Fun.Base.regions {B : Cut2} {mB : List (Nat × Nat)} {g : Nat → BitVec 64} (hb : x.Base g) (hrs : B.rs = x.rs ++ mB) :
    B.regions g = x.bl ++ mB.map fun p ↦ (g p.1, p.2) := by
  simp only [Cut.regions, hrs, List.map_append]
  rw [show x.rs.map (fun p ↦ (g p.1, p.2)) = x.bl from hb]

end

section
variable [Host] {x : Fun} {old cur cur' : List Region} {k : Nat} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {rt : Runtime}

/-- **A walk from a cut** is a run inside a segment. -/
theorem Fun.At.walk (hA : x.At k cur A P g st) {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (x.tr rt cur) Q st') lv) :
    Eventually (x.tr rt cur) Q st :=
  hA.at2.walkR allocRun hp hA.inn hw hret cont

/-- The regions of a cut are the function's own bytes or in its blocks. -/
theorem Fun.Ok.inn (h : x.Ok old) {mB : List (Nat × Nat)} (hrs : B.rs = x.rs ++ mB) (hro : ∀ r < x.rs.length, r ∈ B.ro ↔ r ∈ x.ro)
    (hb : x.Base g)
    (hW : ∀ r, x.rs.length ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → x.Win cur B r b n) :
    B.In (AllocRd (x.S + x.F) x.R x.W x.m0 cur) (AllocWr (x.S + x.F) x.W x.m0 cur) g := by
  intro r b n hr i hi
  by_cases hlt : r < x.rs.length
  · have hr' : x.bl[r]? = some (b, n) := by
      rw [hb.regions hrs, List.getElem?_append_left (by rw [h.len]; exact hlt)] at hr
      exact hr
    refine ⟨((h.size r b n hr').1.2.2 i hi).1.nil, fun hn ↦ ?_⟩
    rcases h.wr r b n hr' (fun hx ↦ hn ((hro r hlt).mpr hx)) i hi with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
  · rcases hW r (Nat.le_of_not_lt hlt) b n hr with ⟨h1, -, h2, -⟩ | ⟨-, p, hp, hw⟩
    · exact ⟨(h1.2.2 i hi).1.nil, fun hn ↦ .inl (h2 hn i hi)⟩
    · have hin := hw.byte hi
      exact ⟨.inr (.inr (.inr (.inr ⟨p, hp, hin⟩))), fun _ ↦ .inr (.inr ⟨p, hp, hin⟩)⟩

/-- **A leaf at the next cut**: the base regions' ghosts kept, the new regions windows. -/
theorem Fun.At.next (h : x.Ok old) (hA : x.At k cur A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B x.rs.length S lim = true) {mB : List (Nat × Nat)} (hrs : B.rs = x.rs ++ mB)
    (hro : ∀ r < x.rs.length, r ∈ B.ro ↔ r ∈ x.ro) (hb : x.Base (gOf σ (A.envAt k g st.data))) (hcur : x.Cur cur st'.data.dmem)
    (hW : ∀ r, x.rs.length ≤ r → ∀ b n, (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      x.Win cur B r b n ∧ Mapped st'.data.dmem b n ∧ NoWrap b n ∧ 0 < n)
    (hpair : ∀ r r2, x.rs.length ≤ r → x.rs.length ≤ r2 → r ≠ r2 → ∀ b n b2 n2,
      (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf σ (A.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    x.At k cur B P' (gOf σ (A.envAt k g st.data)) st' := by
  refine ⟨At2.next hA.at2 hm hpc hok ?_ hal hbd (fun _ _ ↦ .inr trivial) hP, h.inn hrs hro hb fun r hr b n hbn ↦ (hW r hr b n hbn).1⟩
  intro r hr b n hbn
  obtain ⟨hw, hmap, hnw, hpos⟩ := hW r hr b n hbn
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro2 ↦ ?_, fun hnb i hi ho ↦ ?_, fun hbn' i hi ↦ ?_⟩
  · by_cases h2 : x.rs.length ≤ r2
    · exact hpair r r2 hr h2 (Ne.symm hne) b n b2 n2 hbn hb2 hro2
    · have h2 := Nat.lt_of_not_le h2
      have hb2' : x.bl[r2]? = some (b2, n2) := by
        rw [hb.regions hrs, List.getElem?_append_left (by rw [h.len]; exact h2)] at hb2
        exact hb2
      rcases hw with ⟨-, -, -, hap⟩ | ⟨-, p, hp, hw⟩
      · exact hap r2 b2 n2 hb2' (hro2.imp_right fun hx hx' ↦ hx ((hro r2 h2).mpr hx'))
      · obtain ⟨hc, hn2⟩ := h.size r2 b2 n2 hb2'
        exact apart_own hpos hn2 (fun i hi ↦ (hcur p hp).2.2 _ (hw.byte hi)) fun i hi ↦ (hc.2.2 i hi).1
  · rcases hw with ⟨hc, -⟩ | ⟨hbr, -⟩
    · exact ho.elim (hc.2.2 i hi).2 fun hx ↦ hx (hc.2.2 i hi).1
    · exact hnb hbr
  · rcases hw with ⟨-, hx, -⟩ | ⟨-, p, hp, hw⟩
    · exact absurd hbn' hx
    · exact .inl (.inr ((hcur p hp).2.2 _ (hw.byte hi)))

/-- **The return**: at the return address, RSP `8` above the entry's, the callee-saved registers the entry's. -/
theorem Fun.At.exit (hA : x.At k cur A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk x.F A.toCut S a lim = true) : st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      ∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r := by
  obtain ⟨h1, h2, h3, -⟩ := hA.at2.exit hm hpc hok
  exact ⟨h1, h2, h3.regs⟩

/-- The function's own bytes stay data memory. -/
theorem Fun.At.mapped (hA : x.At k cur A P g st) {q : BitVec 64} (hq : x.Own q) (hm : (x.m0.dmem.get? q).isSome) :
    (st.data.dmem.get? q).isSome :=
  KeptRel.getRt hA.at2.kept (fun h ↦ h hq) hm

/-- A callee's stack below the frame. -/
theorem Fun.Ok.low (h : x.Ok old) {d : MachineData} (hsp : rspOf d = x.base) : ∀ q, scratch d x.S q ↔ x.Low q := fun q ↦ by
  obtain ⟨h1, h2, h3, h4⟩ := h.rsp
  unfold scratch Fun.Low
  rw [hsp, show x.base - BitVec.ofNat 64 x.S = rspOf x.m0 - BitVec.ofNat 64 (x.S + x.F) by
    apply BitVec.eq_of_toNat_eq
    rw [h3, BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
    omega]

/-- **A callee's stack is the function's**: `x.S` bytes below the frame, and its return address in the frame. -/
theorem Fun.Ok.stack (h : x.Ok old) {d : MachineData} (hsp : rspOf d = x.base) (hF : 0 < x.F)
    (hm : ∀ q, x.Own q → (x.m0.dmem.get? q).isSome → (d.dmem.get? q).isSome) :
    StackOk d x.S ∧ ∀ q, scratchRet d x.S q → scratchRet x.m0 (x.S + x.F) q := by
  obtain ⟨h1, h2, h3, h4⟩ := h.rsp
  have h5 := h.fn.stack.2.2
  have he : rspOf d - BitVec.ofNat 64 x.S = rspOf x.m0 - BitVec.ofNat 64 (x.S + x.F) := by
    apply BitVec.eq_of_toNat_eq
    rw [hsp, h3, BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
    omega
  have key : ∀ q, scratchRet d x.S q → scratchRet x.m0 (x.S + x.F) q := fun q hq ↦ by
    unfold scratchRet InRange at *
    rw [he] at hq
    omega
  refine ⟨⟨by rw [hsp, h4]; omega, by rw [hsp, h4]; omega, fun i hi ↦ ?_⟩, key⟩
  have hs : scratchRet d x.S (rspOf d - BitVec.ofNat 64 x.S + BitVec.ofNat 64 i) := inRange_base_add hi
  refine hm _ (.inr (.inr (.inl (key _ hs)))) ?_
  rw [he]
  exact h5 i (by omega)

/-- **The cut after a call that writes only the callees' stack**, the cut's regions those of the call. -/
theorem Fun.At.quiet (hA : x.At k cur A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {i : Nat} (hi : B.i = i)
    {p : Nat} {lim : List (Nat × Nat × Nat)} (hok : callOk2 [] [] [] A B p S lim [] [] = true) (hp : B.rs.length ≤ p)
    {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + i)) (hsp2 : rspOf st2.data = rspOf st'.data + 8#64)
    (hregs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st'.data.regs.get64 r)
    (hs : SameOutside st'.data.dmem st2.data.dmem x.Low) (hk : Kept st'.data.dmem st2.data.dmem)
    (hlow : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n, ¬ x.Low (b + BitVec.ofNat 64 i))
    (hin : B.In (AllocRd (x.S + x.F) x.R x.W x.m0 cur) (AllocWr (x.S + x.F) x.W x.m0 cur) (gC [] [] [] (A.envAt k g st.data) st2.data))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC [] [] [] (A.envAt k g st.data) st2.data) st2.data) =
      (B.envAt k (gC [] [] [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC [] [] [] (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hP : P' (gC [] [] [] (A.envAt k g st.data) st2.data) st2.data) :
    x.At k cur B P' (gC [] [] [] (A.envAt k g st.data) st2.data) st2 := by
  refine ⟨At2.call_result (Qc := fun _ d ↦ d = st2.data) (Rc := x.Low) hA.at2 hm hi hok hpc2 hsp2 rfl fun st3 e ↦ ?_, hin⟩
  rw [e]
  exact ⟨CallEff.toRel ⟨hs.mono fun _ h ↦ .inr (.inl h), fun _ h ↦ .inl (.inl h), hlow, hk, hregs⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none hp, hal, hbd, fun _ _ ↦ .inr (.inl trivial), hP⟩

/-- **The cut after a call of a function that allocates**, made from the frame's base, by a cut with the base regions alone. The callee
writes its return slot and the ranges `clim` of the caller's regions (`hW'`); it held the blocks `cs`, and leaves `cs'`. -/
theorem Fun.At.call (h : x.Ok old) {cs' rest : List Region} (hA : x.At k cur A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {i : Nat} (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B x.rs.length S lim ((0, 0, 8) :: clim) [] = true) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + i)) (hsp : rspOf st'.data = x.base) (hsp2 : rspOf st2.data = rspOf st'.data + 8#64)
    (hregs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st'.data.regs.get64 r) {W' : BitVec 64 → Prop}
    (hf : Framed (x.S + x.F) x.R x.W x.m0 rest x.S W' st'.data st'.data.dmem cs' st2.data.dmem)
    (hW' : ∀ q, W' q → InLim (A.envAt k g st.data) clim q) (hrsA : A.rs = x.rs) (hbA : x.Base g) (hrsB : B.rs = x.rs)
    (hro : ∀ r < x.rs.length, r ∈ B.ro ↔ r ∈ x.ro) (hb : x.Base (gC σ res resM (A.envAt k g st.data) st2.data))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
      (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2)
    (hP : P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    x.At k cur' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.rsp
  obtain ⟨l, hl⟩ := h.first
  have hregA : A.regions g = x.bl := by
    have := hbA.regions (B := A) (mB := []) (by rw [hrsA, List.append_nil])
    rwa [List.map_nil, List.append_nil] at this
  have h0 : (A.envAt k g st.data).regions[0]? = some (x.base, x.F + 8) := by
    show (A.regions g)[0]? = _
    rw [hregA, hl]
    rfl
  -- the callee's stack
  have hlow : ∀ q, scratch st'.data x.S q → x.Low q := fun q hq ↦ by
    unfold scratch at hq
    rw [hsp] at hq
    rwa [show x.base - BitVec.ofNat 64 x.S = rspOf x.m0 - BitVec.ofNat 64 (x.S + x.F) by
      apply BitVec.eq_of_toNat_eq
      rw [h3, BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
      omega] at hq
  have hret : ∀ q, scratchRet st'.data x.S q → ¬ scratch st'.data x.S q → InLim (A.envAt k g st.data) [(0, 0, 8)] q := by
    intro q hq hn
    refine ⟨_, List.mem_singleton_self _, x.base, x.F + 8, h0, ?_⟩
    unfold scratchRet InRange at hq
    unfold scratch InRange at hn
    rw [hsp] at hq hn
    have e : (x.base - BitVec.ofNat 64 x.S).toNat = x.base.toNat - x.S := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have := q.isLt
    rw [BitVec.toNat_sub, e] at hq hn
    show x.base.toNat + 0 ≤ q.toNat ∧ q.toNat < x.base.toNat + 8
    omega
  refine ⟨At2.call_result (Qc := fun _ d ↦ d = st2.data) (Rc := fun q ↦ scratch st'.data x.S q ∨ ¬ x.Own q) hA.at2 hm hi hok hpc2
    hsp2 rfl fun st3 e ↦ ?_, h.inn (mB := []) (by rw [hrsB, List.append_nil]) hro hb fun r hr b n hbn ↦ ?_⟩
  · rw [e]
    refine ⟨⟨fun q hq ↦ ?_, fun q hq ↦ .inl (hq.imp (hlow q) id), fun r b n hr i hi hq ↦ ?_, ?_, hregs⟩,
      fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by rw [hrsB]), hal, hbd, fun _ _ ↦ .inr (.inl trivial), hP⟩
    · have hown : x.Own q := Classical.byContradiction fun hn ↦ hq (.inr (.inl (.inr hn)))
      have hns : ¬ scratch st'.data x.S q := fun hs ↦ hq (.inr (.inl (.inl hs)))
      refine hf.same q hown.nil (fun hw ↦ hq (.inl ?_)) fun hs ↦ hq (.inl ?_)
      · obtain ⟨c, hc, h⟩ := hW' q hw
        exact ⟨c, List.mem_cons_of_mem _ hc, h⟩
      · obtain ⟨c, hc, h⟩ := hret q hs hns
        rw [List.mem_singleton] at hc
        exact ⟨c, hc ▸ List.mem_cons_self .., h⟩
    · have hr' : x.bl[r]? = some (b, n) := by rw [← hregA]; exact hr
      obtain ⟨h5, h6⟩ := (h.size r b n hr').1.2.2 i hi
      exact hq.elim (fun hs ↦ h6 (hlow _ hs)) fun hx ↦ hx h5
    · exact KeptOff.map_rt (R := fun q ↦ ¬ x.Own q)
        (f := fun Q q ↦ (scratch st'.data x.S q ∨ ¬ x.Own q) ∧ (Q q ∨ Unm x.m0 q))
        (fun q hq hm ↦ hf.mapped q (Classical.not_not.1 hq).nil hm) fun _ hq ↦ ⟨.inr hq, .inl hq⟩
  · rw [Cut.regions_get, hrsB, List.getElem?_eq_none hr] at hbn
    cases hbn

end

end

#guard_axioms Fun.At.next
#guard_axioms Fun.At.exit
#guard_axioms Fun.At.call

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
