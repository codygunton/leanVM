module

public import ProverX64V3Clmul.Ntt.Transpose.Tile
public import ProverX64V3Clmul.Pool.Basic
public import ProverAsm.Commit.X64.Mem
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s cuts in a memory that other workers write

`At2` states a cut with the memory at the entry. A claim's segment starts where other workers have written since. So a
boundary keeps only what the claim's own bytes say of the cut (`Anch`): the program counter, the registers, the regions
and the words of the frame.

- `Anch.of`: a cut that a run reached gives it.
- `Anch.move`: it stays when the other bytes change (`movable` lists what the cut's template must be).
- `Anch.at2`: it is the cut again, for a call whose entry memory is a memory that differs from the present one in the
  cell only.
- `Anch.back`: the caller of a function, seen from the call: the cut at the function's return, for each state with the
  callee-saved registers and the memory as at the call. So a segment that ends inside a callee keeps its caller.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- A value of ghosts, region addresses, labels and literals: it reads no register and no memory. -/
def ghostVal : Sym → Bool
  | .lit _ | .var _ | .ptr _ _ | .label _ => true
  | .bin _ _ a b => ghostVal a && ghostVal b
  | _ => false

/-- An alias that stays: a ghost, or a word of a region that is not the cell. -/
def aliasOk (C : Cut2) : Sym → Bool
  | .var _ => true
  | .load r o n => decide (r ≠ 8) && decide (o + n ≤ sizeAt C.toCut r)
  | _ => false

/-- **A template that stays** when memory changes outside its regions, and in the cell: its values are ghosts, its words
and its aliases are not in the cell. It has the frame as region 0, with the return address, and no born region. -/
def movable (C : Cut2) : Bool :=
  C.regs.all (fun p => C.S.reg p.1 == some p.2 && ghostVal p.2) &&
  C.words.all (fun w => decide (w.r ≠ 8) && decide (w.off + w.n ≤ sizeAt C.toCut w.r) && ghostVal w.v) &&
  C.labels.all (fun p => C.S.labels.lookup p.1 == some p.2) &&
  C.aliases.all (fun q => C.S.aliases.lookup q.1 == some q.2 && aliasOk C q.1) &&
  C.bounds.isEmpty && C.vregs.isEmpty && C.born.isEmpty && C.words.contains ⟨0, 176, 8, .var 16⟩ &&
  C.rs[0]? == some (17, 184)

/-- **At cut `C` of the closure entered with the registers of `m0`**, `r16` its return address, by the claim's own
bytes: the ghosts `g`, the regions data memory, the registers and the words of the template. -/
structure Anch [Host] (k : Nat) (m0 : MachineData) (r16 : BitVec 64) (C : Cut2) (g : Nat → BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + C.i)
  regs : ∀ r : Reg64, g r.idx = m0.regs.get64 r
  ret : g 16 = r16
  base : g 17 + BitVec.ofNat 64 176 = rspOf m0
  wf : (C.envAt k g st.data).WFRo
  m : Match (C.envAt k g st.data) C.S st.data

end

public section

/-- What `movable` says. -/
theorem movable_iff {C : Cut2} (h : movable C = true) :
    (∀ p ∈ C.regs, C.S.reg p.1 = some p.2 ∧ ghostVal p.2 = true) ∧
      (∀ w ∈ C.words, w.r ≠ 8 ∧ w.off + w.n ≤ sizeAt C.toCut w.r ∧ ghostVal w.v = true) ∧
      (∀ p ∈ C.labels, C.S.labels.lookup p.1 = some p.2) ∧
      (∀ q ∈ C.aliases, C.S.aliases.lookup q.1 = some q.2 ∧ aliasOk C q.1 = true) ∧
      C.bounds = [] ∧ C.vregs = [] ∧ C.born = [] ∧ (⟨0, 176, 8, .var 16⟩ : Write) ∈ C.words ∧
      C.rs[0]? = some (17, 184) := by
  simp only [movable, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, fun w hw => ⟨(h2 w hw).1.1, (h2 w hw).1.2, (h2 w hw).2⟩, h3, h4, h5, h6, h7, h8, h9⟩

/-- A range within a region's recorded size is in the region. -/
theorem cut_byte {C : Cut} {g : Nat → BitVec 64} {r o n i : Nat} (h : o + n ≤ sizeAt C r) (hi : i < n) :
    ∃ b N, (C.regions g)[r]? = some (b, N) ∧ o + i < N := by
  unfold sizeAt at h
  cases hc : C.rs[r]? with
  | none =>
    rw [hc] at h
    have h : o + n ≤ 0 := h
    omega
  | some q =>
    rw [hc] at h
    have h : o + n ≤ q.2 := h
    exact ⟨g q.1, q.2, by rw [Cut.regions_get, hc]; rfl, by omega⟩

section
variable [Host] {k : Nat} {m0 : MachineData} {r16 : BitVec 64} {C : Cut2} {g : Nat → BitVec 64} {st : MachineState}

/-- **A value of ghosts is the same in each state.** -/
theorem ghostVal_eval {d d' : MachineData} : ∀ {s : Sym}, ghostVal s = true →
    s.eval (C.envAt k g d') = s.eval (C.envAt k g d)
  | .lit _, _ | .var _, _ | .ptr _ _, _ | .label _, _ => rfl
  | .bin op w a b, h => by
    simp only [ghostVal, Bool.and_eq_true] at h
    show op.apply w _ _ = op.apply w _ _
    rw [ghostVal_eval h.1, ghostVal_eval h.2]
  | .reg _, h | .load .., h | .loadx .., h | .retAddr, h | .vreg _ _, h | .un .., h | .tern .., h | .ite .., h => by
    simp [ghostVal] at h

/-- The byte `o + i` of region `r`, from the region's base. -/
theorem env_byte {d : MachineData} {r o i N : Nat} {b : BitVec 64} (hb : (C.regions g)[r]? = some (b, N)) :
    (C.envAt k g d).base r + BitVec.ofNat 64 (o + i) = b + BitVec.ofNat 64 (o + i) := by
  rw [Env.base_eq (env := C.envAt k g d) hb]

/-- A region's base is the same in each state. -/
theorem env_base (d d' : MachineData) (r : Nat) : (C.envAt k g d').base r = (C.envAt k g d).base r := rfl

/-- A word of a region, as the environment of the cut at `d` loads it. -/
theorem env_load (d : MachineData) (r o n : Nat) : (Sym.load r o n).eval (C.envAt k g d) =
    BitVec.ofNat 64 (wordOf d.dmem ((C.envAt k g d).base r + BitVec.ofNat 64 o) n) :=
  ProverX64V3Clmul.Pool.load_eq_wordOf (C.envAt k g d) r o

/-- **An alias is the same in two states** whose memories agree on the regions but the cell. -/
theorem aliasOk_eval {d d' : MachineData}
    (hag : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (C.regions g)[r]? = some (b, n) → r ≠ 8 → ∀ i < n,
      d'.dmem.get? (b + BitVec.ofNat 64 i) = d.dmem.get? (b + BitVec.ofNat 64 i)) :
    ∀ {s : Sym}, aliasOk C s = true → s.eval (C.envAt k g d') = s.eval (C.envAt k g d)
  | .var _, _ => rfl
  | .load r o n, h => by
    simp only [aliasOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have hw : wordOf d'.dmem ((C.envAt k g d).base r + BitVec.ofNat 64 o) n =
        wordOf d.dmem ((C.envAt k g d).base r + BitVec.ofNat 64 o) n := by
      unfold wordOf
      congr 1
      refine List.map_congr_left fun i hi => ?_
      obtain ⟨b, N, hb, hlt⟩ := cut_byte (g := g) h.2 (List.mem_range.1 hi)
      have e : d'.dmem.get? ((C.envAt k g d).base r + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
          d.dmem.get? ((C.envAt k g d).base r + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, env_byte hb]
        exact hag r b N hb h.1 _ hlt
      rw [e]
    rw [env_load d', env_load d, env_base d d', hw]
  | .lit _, h | .ptr _ _, h | .label _, h | .bin .., h | .reg _, h | .loadx .., h | .retAddr, h | .vreg _ _, h
  | .un .., h | .tern .., h | .ite .., h => by simp [aliasOk] at h

/-- **A cut that a run reached**, from the memory `d0` where the return address is `r16`. -/
theorem Anch.of {d0 : DataMem} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k { m0 with dmem := d0 } 176 Out H C P g st rel) (hr : word d0 (rspOf m0) = r16) :
    Anch k m0 r16 C g st :=
  ⟨hA.pc, hA.fixed.regs, hA.fixed.ret.trans hr, hA.fixed.base, hA.wf, hA.m⟩

/-- **The cut stays** in a state with its registers, and with its regions as they were, but the cell, which has to be
data memory only. -/
theorem Anch.move (h : Anch k m0 r16 C g st) (hC : movable C = true) {d : MachineData}
    (hregs : ∀ p ∈ C.regs, d.regs.get64 p.1 = st.data.regs.get64 p.1)
    (hmap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (C.regions g)[r]? = some (b, n) → Mapped d.dmem b n)
    (hag : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (C.regions g)[r]? = some (b, n) → r ≠ 8 → ∀ i < n,
      d.dmem.get? (b + BitVec.ofNat 64 i) = st.data.dmem.get? (b + BitVec.ofNat 64 i)) :
    Anch k m0 r16 C g ⟨d, st.pc⟩ := by
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := movable_iff hC
  refine ⟨h.pc, h.regs, h.ret, h.base, ⟨h.wf.noWrap, hmap, h.wf.disjointOf⟩, Cut2.match_of (fun p hp => ?_)
    (fun w hw i hi => ?_) (fun p hp => h.m.labels _ _ (c3 p hp)) (fun q hq => ?_)
    (fun p hp => by rw [c6] at hp; cases hp) fun p hp => by rw [c5] at hp; cases hp⟩
  · exact (hregs p hp).trans ((h.m.regs _ _ (c1 p hp).1).trans (ghostVal_eval (c1 p hp).2).symm)
  · obtain ⟨w8, wn, wv⟩ := c2 w hw
    obtain ⟨b, N, hb, hlt⟩ := cut_byte (g := g) wn hi
    have old := h.m.known w hw i hi
    rw [env_byte hb] at old
    refine (congrArg (fun a => d.dmem.get? a) (env_byte (d := d) hb)).trans
      ((hag _ b N hb w8 _ hlt).trans (old.trans ?_))
    exact congrArg (fun v => some (NativeRustcX64.Sym.byteOf v i)) (ghostVal_eval wv).symm
  · exact (aliasOk_eval hag (c4 q hq).2).trans (h.m.aliases _ _ _ (c4 q hq).1)

/-- The return address is in the frame. -/
theorem Anch.word (h : Anch k m0 r16 C g st) (hC : movable C = true) :
    NativeRustcX64.word st.data.dmem (rspOf m0) = r16 := by
  obtain ⟨-, -, -, -, -, -, -, c8, c9⟩ := movable_iff hC
  have hb : (C.regions g)[0]? = some (g 17, 184) := by
    rw [Cut.regions_get, c9]
    rfl
  refine ProverAsm.Commit.X64.word_of_bytes fun i hi => ?_
  have e : st.data.dmem.get? ((C.envAt k g st.data).base 0 + BitVec.ofNat 64 (176 + i)) =
      some (NativeRustcX64.Sym.byteOf (g 16) i) := h.m.known _ c8 i hi
  rw [env_byte hb, BitVec.ofNat_add, ← BitVec.add_assoc, h.base] at e
  rw [← h.ret]
  exact e

/-- **The cut again**, for a call entered at the memory `d0`. The present memory differs from it in the bytes of `X`
only, which the cut lets change, and keeps its data memory. -/
theorem Anch.at2 (h : Anch k m0 r16 C g st) (hC : movable C = true) {d0 : DataMem} (hk : Kept d0 st.data.dmem)
    {X : BitVec 64 → Prop} (hs : SameOutside d0 st.data.dmem X) (hw : NativeRustcX64.word d0 (rspOf m0) = r16)
    (hX : ∀ a, X a → InLim (C.envAt k g st.data) C.dirty a) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {rel : Option (BitVec 64 → Prop)}
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (C.regions g)[r]? = some (b, n) → ∀ i < n,
      ¬ Out (b + BitVec.ofNat 64 i))
    (hP : P g st.data) : At2 k { m0 with dmem := d0 } 176 Out H C P g st rel := by
  obtain ⟨-, -, -, -, -, -, c7, -⟩ := movable_iff hC
  exact ⟨h.pc, ⟨h.regs, h.ret.trans hw.symm, h.base⟩, h.wf, h.m, Kept.toRel hk, hs.mono fun a ha => .inl (hX a ha),
    fun r b n hb _ => hout r b n hb, fun r hr => (by rw [c7] at hr; cases hr), hP⟩

/-- **The caller seen from a call**: from the cut `A` and the walk's leaf `S` at the call, the cut `B` at the return, in
any state with the callee-saved registers, the memory of the call, and RSP above the return address. -/
theorem Anch.back {d0 : DataMem} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {R : BitVec 64 → Prop} {A B : Cut2} {S : SState}
    {st1 : MachineState} (hA : At2 k { m0 with dmem := d0 } 176 Out H A P g st (rtRel R))
    (hr : NativeRustcX64.word d0 (rspOf m0) = r16) (hm : Match (A.envAt k g st.data) S st1.data)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σ res [] A B p S lim clim [] = true) (hp : B.rs.length ≤ p)
    (hbd : B.bounds = []) {d2 : MachineData}
    (hregs : ∀ r, calleeSaved r = true → d2.regs.get64 r = st1.data.regs.get64 r)
    (hsp : rspOf d2 = rspOf st1.data + 8#64) (hdm : d2.dmem = st1.data.dmem)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) d2) d2) =
      (B.envAt k (gC σ res [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    Anch k m0 r16 B (gC σ res [] (A.envAt k g st.data) d2) ⟨d2, Host.addrOf (k + B.i)⟩ := by
  refine Anch.of (Out := Out) (H := fun _ _ => True) (P := fun _ _ => True) (rel := rtRel R)
    (At2.call_result (st2 := ⟨d2, Host.addrOf (k + B.i)⟩) (Qc := fun _ d => d = d2) (Rc := fun _ => False)
      hA hm rfl hok rfl hsp rfl ?_) hr
  intro s e
  have hd : s.data = d2 := e
  rw [hd]
  refine ⟨⟨fun a _ => congrArg (fun m : DataMem => m.get? a) hdm, fun _ h => h.elim, fun _ _ _ _ _ _ h => h, ?_, hregs⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, hal, fun q hq => (by rw [hbd] at hq; cases hq),
    fun _ _ => .inr (.inl trivial), trivial⟩
  rw [hdm]
  exact Kept.toRel fun _ h => h

/-- The GOT slots' ghosts, at a cut with the closure's labels. -/
theorem Anch.got (h : Anch k m0 r16 C g st) (hl : C.labels = labs) (h2 : C.rs[2]? = some (18, 8))
    (h3 : C.rs[3]? = some (19, 8)) : g 18 = gotAddr "memcpy" ∧ g 19 = gotAddr "memset" := by
  have hlab : C.S.labels = labs := hl
  have hreg : ∀ (r : Nat) (p : Nat × Nat), C.rs[r]? = some p →
      (C.envAt k g st.data).regions[r]? = some (g p.1, p.2) := fun r p h => by
    show (C.regions g)[r]? = _
    rw [Cut.regions_get, h, Option.map_some]
  exact ⟨(Env.base_eq (hreg 2 (18, 8) h2)).symm.trans
      (h.m.labels _ 2 ((congrArg (List.lookup ("memcpy" ++ "@GOTPCREL")) hlab).trans rfl)),
    (Env.base_eq (hreg 3 (19, 8) h3)).symm.trans
      (h.m.labels _ 3 ((congrArg (List.lookup ("memset" ++ "@GOTPCREL")) hlab).trans rfl))⟩

end

/-- The templates of the boundaries stay. -/
theorem movable_c15 : movable c15 = true := by decide +kernel
theorem movable_head : movable head = true := by decide +kernel
theorem movable_c365 : movable c365 = true := by decide +kernel
theorem movable_c98 : movable c98 = true := by decide +kernel
theorem movable_c379 : movable c379 = true := by decide +kernel

end

#guard_axioms Anch.move
#guard_axioms Anch.at2
#guard_axioms Anch.back
#guard_axioms movable_c379

end ProverX64V3Clmul.Ntt.Transpose
