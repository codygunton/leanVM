module

public import ProverAsm.Bus.X64.Sort.Qs.Leaf
public import Elf.X64.Sym.Cfg.Div

/-!
# A cut seen with a smaller frame

A function whose frame holds locals at addresses it computes from an index (`-16(%rsp,%r10)`) can place them only as
regions of their own, which must be apart from the frame. Seen with a frame of only its top `F'` bytes, those locals
are the stack below the frame, outer memory, where a cut's born regions may lie (`RegOkS`).

`AtQ.shrink`: a cut whose first region is the frame, its others read only (a GOT slot's label region), its registers RSP
(an offset in the frame) and ghosts, its words ghosts in the frame or in its other regions, holds with the frame's top
`F'` bytes as the frame (`shrinkC`): ghost 17 moved up by `F - F'`, the offsets in the frame down by it, the other
regions kept. `AtQ.grow` goes back, for a cut with no aliases or bounds: a callee is entered at the whole frame's base.
-/

namespace ProverAsm.Bus.X64.Sort.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- A register of a cut that `shrinkC` takes: a pointer into the frame, or a ghost other than the frame's base. -/
def shrinkReg : Reg64 × Sym → Bool
  | (_, .ptr 0 _) => true
  | (_, .var j) => j != 17
  | _ => false

/-- A word of a cut that `shrinkC` takes: in the frame's top, a ghost other than the frame's base; in another region,
such a ghost or a label's address. -/
def shrinkWord (d : Nat) (w : Write) : Bool :=
  if w.r = 0 then decide (d ≤ w.off) && match w.v with
    | .var j => j != 17
    | _ => false
  else match w.v with
    | .var j => j != 17
    | .label _ => true
    | _ => false

/-- A register with its frame offset `d` less. -/
def shiftReg (d : Nat) (p : Reg64 × Sym) : Reg64 × Sym :=
  match p.2 with
  | .ptr 0 o => (p.1, .ptr 0 (o - d))
  | _ => p

/-- A word with its frame offset `d` less; a word of another region kept. -/
def shiftWord (d : Nat) (w : Write) : Write := if w.r = 0 then { w with off := w.off - d } else w

/-- The cut `c` with the frame's top `F'` bytes as its frame, `d` bytes above the base; its other regions, label
regions and read-only regions kept. -/
def shrinkC (c : Cut2) (d F' : Nat) : Cut2 where
  i := c.i
  rs := (17, F' + 8) :: c.rs.tail
  regs := c.regs.map (shiftReg d)
  words := c.words.map (shiftWord d)
  dirty := [(0, 0, F')]
  labels := c.labels
  ro := c.ro
  ret := c.ret

/-- What `AtQ.shrink` asks of the cut: its first region the frame, writable, its others' bases other ghosts than the
frame's; every register's value the cut's lookup, every label's region the cut's lookup and not the frame; its
registers and words those `shrinkC` takes; no vector registers or born regions. -/
def ShrinkOk (c : Cut2) (F d : Nat) : Bool :=
  c.rs.head? == some (17, F + 8) && c.rs.tail.all (fun p => p.1 != 17) && !c.ro.contains 0 &&
    c.dirty == [(0, 0, F)] && c.regs.all shrinkReg &&
    c.regs.all (fun q => c.regs.lookup q.1 == some q.2) && c.words.all (shrinkWord d) &&
    c.labels.all (fun q => q.2 != 0 && c.labels.lookup q.1 == some q.2) && c.vregs.isEmpty && c.born.isEmpty

theorem cutS_reg (c : Cut2) (r : Reg64) : c.S.reg r = some ((c.regs.lookup r).getD (.reg r)) := by
  show ((allRegs.map fun r => some ((c.regs.lookup r).getD (.reg r)))[r.idx]?).getD none = _
  rw [allRegs_map_getElem?]
  rfl

theorem ofInt_sub_nat (o : Int) (d : Nat) :
    BitVec.ofNat 64 d + BitVec.ofInt 64 (o - d) = BitVec.ofInt 64 o := by
  rw [show BitVec.ofNat 64 d = BitVec.ofInt 64 (d : Int) from (BitVec.ofInt_natCast 64 d).symm, ← BitVec.ofInt_add]
  congr 1
  omega

section
variable [Host] {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz F : Nat} {Le : α → α → Prop}
  {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List α} {m0 : MachineData}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **The frame's top as the frame**: a cut whose first region is the frame (`ShrinkOk`) holds with the top `F'` bytes
of the frame as the frame, ghost 17 their base, its other regions kept, given its facts there. -/
theorem AtQ.shrink (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) {F' : Nat} (hF' : F' ≤ F)
    (hA : AtQ sz F k S σ xs m0 c P g st) (hok : ShrinkOk c F (F - F') = true)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P' (setG g 17 (g 17 + BitVec.ofNat 64 (F - F'))) st.data) :
    AtQ sz F' k S σ xs m0 (shrinkC c (F - F') F') P' (setG g 17 (g 17 + BitVec.ofNat 64 (F - F'))) st := by
  simp only [ShrinkOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrs, htl⟩, hro0⟩, hd⟩, hrg⟩, hlk⟩, hwd⟩, hlb⟩, hvr⟩, hbn⟩ := hok
  obtain ⟨tl, hrs'⟩ : ∃ tl, c.rs = (17, F + 8) :: tl := by
    cases h : c.rs with
    | nil => rw [h] at hrs; cases hrs
    | cons p tl => rw [h] at hrs; cases hrs; exact ⟨tl, rfl⟩
  have htl' : ∀ p ∈ tl, p.1 ≠ 17 := fun p hp => htl p (by rw [hrs']; exact hp)
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  set d := F - F' with hdd
  set g' := setG g 17 (g 17 + BitVec.ofNat 64 d) with hg'
  have b17 : g 17 = rspOf m0 - BitVec.ofNat 64 F := base_fr hA
  have t17 : (g 17).toNat = (rspOf m0).toNat - F := by rw [b17, rsp_sub (by omega)]
  have e17 : g' 17 = g 17 + BitVec.ofNat 64 d := setG_eq
  have t17' : (g' 17).toNat = (g 17).toNat + d := by rw [e17, toNat_add_ofNat _ _ (by omega)]
  have gne : ∀ j, j ≠ 17 → g' j = g j := fun j h => setG_ne h
  set E := c.envAt k g st.data with hE
  set E' := (shrinkC c d F').envAt k g' st.data with hE'
  have hEr : E.regions = (g 17, F + 8) :: tl.map fun p => (g p.1, p.2) := by
    show c.regions g = _
    rw [Cut.regions, hrs']
    rfl
  have hE'r : E'.regions = (g' 17, F' + 8) :: tl.map fun p => (g p.1, p.2) := by
    show (shrinkC c d F').regions g' = _
    rw [Cut.regions, show (shrinkC c d F').rs = (17, F' + 8) :: c.rs.tail from rfl, hrs', List.tail_cons,
      List.map_cons]
    exact congrArg _ (List.map_congr_left fun p hp => by rw [gne p.1 (htl' p hp)])
  have hR0 : E.regions[0]? = some (g 17, F + 8) := by rw [hEr]; rfl
  have hR0' : E'.regions[0]? = some (g' 17, F' + 8) := by rw [hE'r]; rfl
  have hsucc : ∀ r, E'.regions[r + 1]? = E.regions[r + 1]? := fun r => by rw [hE'r, hEr]; rfl
  have hbase : ∀ r, r ≠ 0 → E'.base r = E.base r := fun r hr => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    simp only [Env.base, hsucc]
  have hro : E'.roRegions = E.roRegions := rfl
  have hE0 : E.base 0 = g 17 := Env.base_eq hR0
  have hE'0 : E'.base 0 = g' 17 := Env.base_eq hR0'
  have hwf := hA.wf
  have hro0' : 0 ∉ E.roRegions := fun h => by
    have : c.ro.contains 0 = true := List.contains_iff_mem.mpr h
    rw [hro0] at this; cases this
  have hn0 := hwf.noWrap 0 _ _ hR0
  -- the frame's top against another region
  have apart0 : ∀ r b n, E.regions[r + 1]? = some (b, n) →
      (g' 17).toNat + (F' + 8) ≤ b.toNat ∨ b.toNat + n ≤ (g' 17).toNat := fun r b n h => by
    have := hwf.disjointOf 0 (r + 1) _ _ _ _ hro0' (by omega) hR0 h
    omega
  refine ⟨hA.pc, ⟨fun r => (gne _ (by cases r <;> decide)).trans (hA.fixed.regs r),
    (gne 16 (by decide)).trans hA.fixed.ret, ?_⟩, ⟨fun r b n h => ?_, fun r b n h i hi => ?_,
      fun r r' b b' n n' hr hne h h' => ?_⟩, ?_, hA.kept, ?_, fun r b n h _ i hi => ?_,
      fun r hr => (by cases hr), hP⟩
  · -- the frame's base
    rw [e17, BitVec.add_assoc, ← BitVec.ofNat_add, show d + F' = F by omega]
    exact hA.fixed.base
  · -- no wrap
    rcases r with _ | r
    · rw [hR0'] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      omega
    · rw [hsucc] at h
      exact hwf.noWrap _ _ _ h
  · -- mapped
    rcases r with _ | r
    · rw [hR0'] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      have := hwf.mapped 0 _ _ hR0 (d + i) (by omega)
      rwa [e17, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hsucc] at h
      exact hwf.mapped _ _ _ h i hi
  · -- apart
    rcases r with _ | r <;> rcases r' with _ | r'
    · exact absurd rfl hne
    · rw [hR0'] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      rw [hsucc] at h'
      exact apart0 r' b' n' h'
    · rw [hR0'] at h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h').symm
      rw [hsucc] at h
      exact (apart0 r b n h).symm
    · rw [hsucc] at h h'
      exact hwf.disjointOf _ _ _ _ _ _ hr hne h h'
  · -- the template
    refine Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => ?_) (fun p hp => by cases hp)
      (fun p hp => by cases hp) (fun p hp => by cases hp)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hv := hA.m.regs q.1 q.2 (by rw [cutS_reg, hlk q hq]; rfl)
      obtain ⟨r, v⟩ := q
      have hg := hrg _ hq
      unfold shiftReg
      match v, hg with
      | .ptr 0 o, _ =>
        show st.data.regs.get64 r = E'.base 0 + BitVec.ofInt 64 (o - d)
        rw [hv]
        show E.base 0 + BitVec.ofInt 64 o = _
        rw [hE0, hE'0, e17, BitVec.add_assoc, ofInt_sub_nat]
      | .var j, hj =>
        rw [hv]
        exact (gne j (by simpa [shrinkReg] using hj)).symm
    · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      have hg := hwd _ hw0
      have hk := hA.m.known w0 hw0
      obtain ⟨r0, o0, n0, v0⟩ := w0
      unfold shiftWord at hi ⊢
      by_cases hr0 : r0 = 0
      · subst hr0
        simp only [shrinkWord, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hg hi ⊢
        obtain ⟨hdo, hv0⟩ := hg
        match v0, hv0 with
        | .var j, hj =>
          have hj' : j ≠ 17 := by simpa using hj
          show st.data.dmem.get? (E'.base 0 + BitVec.ofNat 64 (o0 - d + i)) = some (byteOf (g' j) i)
          rw [gne j hj', hE'0, e17, BitVec.add_assoc, ← BitVec.ofNat_add, show d + (o0 - d + i) = o0 + i by omega,
            ← hE0]
          exact hk i hi
      · simp only [shrinkWord, hr0, ↓reduceIte] at hg hi ⊢
        show st.data.dmem.get? (E'.base r0 + BitVec.ofNat 64 (o0 + i)) = some (byteOf (v0.eval E') i)
        rw [hbase r0 hr0]
        have hev : v0.eval E' = v0.eval E := by
          match v0, hg with
          | .var j, hj => exact gne j (by simpa using hj)
          | .label _, _ => rfl
        rw [hev]
        exact hk i hi
    · have h2 := (hlb p hp).1
      show E'.base p.2 = _
      rw [hbase p.2 h2]
      exact hA.m.labels p.1 p.2 (hlb p hp).2
  · -- the frame's writes: its top, or the stack below it
    have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
    refine hA.frame.mono fun a h => ?_
    rcases h with h | h | h | h
    · obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
      rw [hd, List.mem_singleton] at hq
      subst hq
      rw [show E.regions[0]? = _ from hR0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at h1 h2
      by_cases ht : (g 17).toNat + d ≤ a.toNat
      · exact .inl ⟨(0, 0, F'), List.mem_singleton_self _, g' 17, F' + 8, hR0', by simp; omega, by simp; omega⟩
      · refine .inr (.inr (.inl (.inr (.inl ?_))))
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        omega
    · exact .inr (.inl h)
    · refine .inr (.inr (.inl ?_))
      rcases h with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
        omega
      · exact .inr (.inr h)
    · exact .inr (.inr (.inr h))
  · -- the regions: off the outer memory
    rcases r with _ | r
    · rw [show (shrinkC c d F').regions g' = E'.regions from rfl, hR0'] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      have hn := hA.outer 0 _ _ hR0 (by rw [hbn]; simp) (d + i) (by omega)
      rw [show g' 17 + BitVec.ofNat 64 i = g 17 + BitVec.ofNat 64 (d + i) by
        rw [e17, BitVec.add_assoc, ← BitVec.ofNat_add]]
      intro ho
      rcases ho with ho | ho | ho
      · exact hn (.inl ho)
      · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at ho
        omega
      · exact hn (.inr (.inr ho))
    · rw [show (shrinkC c d F').regions g' = E'.regions from rfl, hsucc] at h
      have hn := hA.outer _ _ _ h (by rw [hbn]; simp) i hi
      have hnw := hwf.noWrap _ _ _ h
      have hap := hwf.disjointOf 0 (r + 1) _ _ _ _ hro0' (by omega) hR0 h
      have ha : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
      intro ho
      rcases ho with ho | ho | ho
      · exact hn (.inl ho)
      · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at ho
        refine hn (.inr (.inl ?_))
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha]
        omega
      · exact hn (.inr (.inr ho))
omit [Host] in
theorem shiftReg_mk (d : Nat) (r : Reg64) (v : Sym) :
    shiftReg d (r, v) = (r, (shiftReg d (Reg64.rax, v)).2) := by
  unfold shiftReg
  split <;> rename_i h <;> simp only at h <;> simp only [h]

omit [Host] in
theorem lookup_shift (d : Nat) (r : Reg64) :
    ∀ l : List (Reg64 × Sym), (l.map (shiftReg d)).lookup r = (l.lookup r).map fun v => (shiftReg d (.rax, v)).2
  | [] => rfl
  | (r', v) :: l => by
    rw [List.map_cons, shiftReg_mk]
    simp only [List.lookup_cons]
    cases h : (r == r')
    · exact lookup_shift d r l
    · rfl

/-- **The whole frame back**: a cut seen with the frame's top `F'` as the frame (`shrinkC`) holds with the whole frame,
when the cut has no aliases or bounds (`ShrinkOk`). -/
theorem AtQ.grow (hpre : Pre At sz Le rt S L σ xs m0) (hS : F ≤ S) {F' : Nat} (hF' : F' ≤ F)
    (hok : ShrinkOk c F (F - F') = true) (hal : c.aliases = []) (hbd : c.bounds = [])
    (hpos : c.rs.all (fun p => 0 < p.2) = true) {g' : Nat → BitVec 64}
    (hA : AtQ sz F' k S σ xs m0 (shrinkC c (F - F') F') P g' st) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P' (setG g' 17 (g' 17 - BitVec.ofNat 64 (F - F'))) st.data) :
    AtQ sz F k S σ xs m0 c P' (setG g' 17 (g' 17 - BitVec.ofNat 64 (F - F'))) st := by
  simp only [ShrinkOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrs, htl⟩, hro0⟩, hd⟩, hrg⟩, hlk⟩, hwd⟩, hlb⟩, hvr⟩, hbn⟩ := hok
  obtain ⟨tl, hrs'⟩ : ∃ tl, c.rs = (17, F + 8) :: tl := by
    cases h : c.rs with
    | nil => rw [h] at hrs; cases hrs
    | cons p tl => rw [h] at hrs; cases hrs; exact ⟨tl, rfl⟩
  have htl' : ∀ p ∈ tl, p.1 ≠ 17 := fun p hp => htl p (by rw [hrs']; exact hp)
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  set d := F - F' with hdd
  set g := setG g' 17 (g' 17 - BitVec.ofNat 64 d) with hg
  have b17' : g' 17 = rspOf m0 - BitVec.ofNat 64 F' := base_fr hA
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 F := by
    rw [hg, setG_eq, b17', BitVec.sub_sub, ← BitVec.ofNat_add, show F' + d = F by omega]
  have t17 : (g 17).toNat = (rspOf m0).toNat - F := by rw [e17, rsp_sub (by omega)]
  have e17' : g' 17 = g 17 + BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    rw [b17', rsp_sub (by omega), toNat_add_ofNat _ _ (by omega), t17]
    omega
  have gne : ∀ j, j ≠ 17 → g j = g' j := fun j h => setG_ne h
  set E := c.envAt k g st.data with hE
  set E' := (shrinkC c d F').envAt k g' st.data with hE'
  have hEr : E.regions = (g 17, F + 8) :: tl.map fun p => (g' p.1, p.2) := by
    show c.regions g = _
    rw [Cut.regions, hrs', List.map_cons]
    exact congrArg _ (List.map_congr_left fun p hp => by rw [gne p.1 (htl' p hp)])
  have hE'r : E'.regions = (g' 17, F' + 8) :: tl.map fun p => (g' p.1, p.2) := by
    show (shrinkC c d F').regions g' = _
    rw [Cut.regions, show (shrinkC c d F').rs = (17, F' + 8) :: c.rs.tail from rfl, hrs', List.tail_cons,
      List.map_cons]
  have hR0 : E.regions[0]? = some (g 17, F + 8) := by rw [hEr]; rfl
  have hR0' : E'.regions[0]? = some (g' 17, F' + 8) := by rw [hE'r]; rfl
  have hsucc : ∀ r, E.regions[r + 1]? = E'.regions[r + 1]? := fun r => by rw [hE'r, hEr]; rfl
  have hbase : ∀ r, r ≠ 0 → E.base r = E'.base r := fun r hr => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    simp only [Env.base, hsucc]
  have hE0 : E.base 0 = g 17 := Env.base_eq hR0
  have hE'0 : E'.base 0 = g' 17 := Env.base_eq hR0'
  have hwf := hA.wf
  have hro0' : 0 ∉ E'.roRegions := fun h => by
    have : c.ro.contains 0 = true := List.contains_iff_mem.mpr h
    rw [hro0] at this; cases this
  -- a byte of the frame below its top: the stack below the top, data memory, none of the outer memory's
  have stk : ∀ a : BitVec 64, (g 17).toNat ≤ a.toNat → a.toNat < (g 17).toNat + d →
      Out sz F' S σ xs m0 a := fun a h1 h2 => by
    refine .inr (.inl ?_)
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  have frb : ∀ i < F + 8, ¬Out sz F S σ xs m0 (g 17 + BitVec.ofNat 64 i) ∧
      (m0.dmem.get? (g 17 + BitVec.ofNat 64 i)).isSome := fun i hi => by
    have hsr : scratchRet m0 S (g 17 + BitVec.ofNat 64 i) := by
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), t17]
      omega
    obtain ⟨hown, hmap⟩ := stack_byte hpre hsr
    refine ⟨fun ho => ?_, hmap⟩
    rcases ho with ho | ho | ho
    · exact hown ho
    · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), t17] at ho
      omega
    · exact (sl_byte hpre ho).2.2 hsr
  -- another region against the frame
  have apart0 : ∀ r b n, E'.regions[r + 1]? = some (b, n) →
      (g 17).toNat + (F + 8) ≤ b.toNat ∨ b.toNat + n ≤ (g 17).toNat := fun r b n h => by
    have hap : (g 17).toNat + d + (F' + 8) ≤ b.toNat ∨ b.toNat + n ≤ (g 17).toNat + d := by
      have := hwf.disjointOf 0 (r + 1) _ _ _ _ hro0' (by omega) hR0' h
      rwa [e17', toNat_add_ofNat _ _ (by omega)] at this
    have hnw := hwf.noWrap _ _ _ h
    have hout : ∀ i < n, ¬Out sz F' S σ xs m0 (b + BitVec.ofNat 64 i) :=
      hA.outer (r + 1) b n h (by show r + 1 ∉ ([] : List Nat); simp)
    have hn : 0 < n := by
      rw [hE'r, List.getElem?_cons_succ, List.getElem?_map] at h
      obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp h
      have := List.all_eq_true.mp hpos p (by rw [hrs']; exact List.mem_cons_of_mem _ (List.mem_of_getElem? hp))
      rw [← (Prod.mk.inj hpe).2]
      simpa using this
    have hFd : d + F' = F := by omega
    by_contra hc
    simp only [not_or, Nat.not_le] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have key : b.toNat + n ≤ (g 17).toNat + d := hap.resolve_left (by omega)
    rcases Nat.lt_or_ge b.toNat (g 17).toNat with hlt | hge
    · exact hout ((g 17).toNat - b.toNat) (by omega) (stk _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
    · exact hout 0 (by omega) (stk _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
  refine ⟨hA.pc, ⟨fun r => (gne _ (by cases r <;> decide)).trans (hA.fixed.regs r),
    (gne 16 (by decide)).trans hA.fixed.ret, ?_⟩, ⟨fun r b n h => ?_, fun r b n h i hi => ?_,
      fun r r' b b' n n' hr hne h h' => ?_⟩, ?_, hA.kept, ?_, fun r b n h _ i hi => ?_,
      fun r hr => (by rw [hbn] at hr; cases hr), hP⟩
  · -- the frame's base
    rw [e17, BitVec.sub_add_cancel]
  · -- no wrap
    rcases r with _ | r
    · rw [hR0] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      omega
    · rw [hsucc] at h
      exact hwf.noWrap _ _ _ h
  · -- mapped
    rcases r with _ | r
    · rw [hR0] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      exact hA.kept.getRt (fun ho => (frb i hi).1 (.inl ho)) (frb i hi).2
    · rw [hsucc] at h
      exact hwf.mapped _ _ _ h i hi
  · -- apart
    rcases r with _ | r <;> rcases r' with _ | r'
    · exact absurd rfl hne
    · rw [hR0] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      rw [hsucc] at h'
      exact apart0 r' b' n' h'
    · rw [hR0] at h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h').symm
      rw [hsucc] at h
      exact (apart0 r b n h).symm
    · rw [hsucc] at h h'
      exact hwf.disjointOf _ _ _ _ _ _ hr hne h h'
  · -- the template
    refine Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => ?_) (fun p hp => by rw [hal] at hp; cases hp)
      (fun p hp => by rw [hvr] at hp; cases hp) (fun p hp => by rw [hbd] at hp; cases hp)
    · obtain ⟨r, v⟩ := p
      have hg := hrg _ hp
      have hv := hA.m.regs r (shiftReg d (.rax, v)).2 (by
        rw [cutS_reg, show (shrinkC c d F').regs = c.regs.map (shiftReg d) from rfl, lookup_shift, hlk _ hp]
        rfl)
      match v, hg with
      | .ptr 0 o, _ =>
        rw [hv]
        show E'.base 0 + BitVec.ofInt 64 (o - d) = E.base 0 + BitVec.ofInt 64 o
        rw [hE0, hE'0, e17', BitVec.add_assoc, ofInt_sub_nat]
      | .var j, hj =>
        rw [hv]
        exact (gne j (by simpa [shrinkReg] using hj)).symm
    · have hg := hwd _ hw
      have hk := hA.m.known (shiftWord d w) (List.mem_map_of_mem hw)
      obtain ⟨r0, o0, n0, v0⟩ := w
      by_cases hr0 : r0 = 0
      · subst hr0
        simp only [shrinkWord, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨hdo, hv0⟩ := hg
        have hk' := hk i (by simpa [shiftWord] using hi)
        match v0, hv0 with
        | .var j, hj =>
          have hj' : j ≠ 17 := by simpa using hj
          show st.data.dmem.get? (E.base 0 + BitVec.ofNat 64 (o0 + i)) = some (byteOf (g j) i)
          simp only [shiftWord, ↓reduceIte] at hk'
          rw [gne j hj', hE0]
          rw [show E'.base 0 = g 17 + BitVec.ofNat 64 d by rw [hE'0, e17'], BitVec.add_assoc, ← BitVec.ofNat_add,
            show d + (o0 - d + i) = o0 + i by omega] at hk'
          exact hk'
      · have hk' := hk i (by simpa [shiftWord, hr0] using hi)
        simp only [shrinkWord, hr0, ↓reduceIte] at hg
        simp only [shiftWord, hr0, ↓reduceIte] at hk'
        show st.data.dmem.get? (E.base r0 + BitVec.ofNat 64 (o0 + i)) = some (byteOf (v0.eval E) i)
        rw [hbase r0 hr0]
        have hev : v0.eval E = v0.eval E' := by
          match v0, hg with
          | .var j, hj => exact gne j (by simpa using hj)
          | .label _, _ => rfl
        rw [hev]
        exact hk'
    · have h2 := (hlb p hp).1
      show E.base p.2 = _
      rw [hbase p.2 h2]
      exact hA.m.labels p.1 p.2 (hlb p hp).2
  · -- the frame's writes
    refine hA.frame.mono fun a h => ?_
    rcases h with h | h | h | h
    · obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
      rw [show (shrinkC c d F').dirty = [(0, 0, F')] from rfl, List.mem_singleton] at hq
      subst hq
      rw [show E'.regions[0]? = _ from hR0'] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at h1 h2
      rw [e17', toNat_add_ofNat _ _ (by omega)] at h1 h2
      exact .inl ⟨(0, 0, F), by rw [hd]; exact List.mem_singleton_self _, g 17, F + 8, hR0, by simp; omega,
        by simp; omega⟩
    · exact .inr (.inl h)
    · rcases h with h | h | h
      · exact .inr (.inr (.inl (.inl h)))
      · by_cases hlo : a.toNat < (rspOf m0).toNat - F
        · refine .inr (.inr (.inl (.inr (.inl ?_))))
          rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
          omega
        · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
          exact .inl ⟨(0, 0, F), by rw [hd]; exact List.mem_singleton_self _, g 17, F + 8, hR0,
            by simp; omega, by simp; omega⟩
      · exact .inr (.inr (.inl (.inr (.inr h))))
    · exact .inr (.inr (.inr h))
  · -- the regions: off the outer memory
    rcases r with _ | r
    · rw [show c.regions g = E.regions from rfl, hR0] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      exact (frb i hi).1
    · rw [show c.regions g = E.regions from rfl, hsucc] at h
      have hn := hA.outer _ _ _ h (by show r + 1 ∉ ([] : List Nat); simp) i hi
      intro ho
      refine hn ?_
      rcases ho with ho | ho | ho
      · exact .inl ho
      · refine .inr (.inl ?_)
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at ho ⊢
        omega
      · exact .inr (.inr ho)
end

end

end ProverAsm.Bus.X64.Sort.Qs
