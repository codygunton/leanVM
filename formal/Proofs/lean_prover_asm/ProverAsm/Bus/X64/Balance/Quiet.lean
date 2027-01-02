module

public import ProverAsm.Bus.X64.Balance.PsKeep
public import ProverAsm.Commit.X64.RegionsRo
public import ProverAsm.Runtime.Hole

/-!
# `leaf::prove_balance`: the part that does not touch the pool (0 to 776)

Up to the samples' end the code makes no call that dispatches. Its cuts take the outer memory of a pool of no thread
(`Quiet`): the runtime's memory at the entry, the stack below the frame and the `ProverState`'s regions. So a cut's
frame says that the pool's memory, the statics and the workers' scratches are as at the entry (`byte_kept`), and no cut
needs to mention them.

- `BalanceInputs`' clauses as the steps use them (`pre_input`, `input_not_out`, `tables_apart`).
- `start_at`: the entry is at `c0`; `byte_kept`, `input_kept`: what a cut's frame keeps.
- `rtAt_leaf`, `rt_call_eff`: the runtime across a leaf and across a call into it.
- `PsKept`: the `ProverState` as at the entry, the entry's live blocks still live, the hole left alone and the new live
  blocks in memory that was not in use.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat wfro_of)

@[expose] public section

/-- **The outer memory of the code that does not dispatch**: `Out` with a pool of no thread. The runtime's memory at the
entry, the stack below the frame and, but the start's regions, the `ProverState`'s regions and what was not data memory.
-/
abbrev Quiet [Kraken.Labels] (σ0 : RtState) (S : Nat) (a : BalanceArgs) (m0 : MachineData) : BitVec 64 → Prop :=
  Out σ0 S 0#64 0#64 0 ⟨fun _ ↦ 0#64, 0, fun _ ↦ (0#64, 0)⟩ a m0

/-- **The function left alone what it must** since the entry: the hole (`HoleKept`), and each new live block lies in
memory that was the runtime's or not data memory (`LiveNew`). -/
def Fresh (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop := HoleKept m0 d ∧ LiveNew σ0 m0 σ

/-- **The `ProverState` as at the entry**: the entry's live blocks still live, its regions' bytes the entry's; the hole
and the new live blocks (`Fresh`). -/
def PsKept (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (σ : RtState) (d : MachineData) : Prop :=
  (∀ b ∈ σ0.live, b ∈ σ.live) ∧ (∀ p, InRegions (psRegs m0 a) p → d.dmem.get? p = m0.dmem.get? p) ∧ Fresh σ0 m0 σ d

/-- **A leaf leaves the hole alone**: it writes only bytes of its regions, which are data memory. -/
theorem leaf_hole [Kraken.Labels] {env : Env} {Sy : SState} {d d' : MachineData} (hm : Match env Sy d')
    (hwf : env.WFRo) (hd : env.mem0 = d.dmem) : HoleKept d d' := by
  intro p _ hn
  rw [← hd] at hn
  rw [hm.outside p fun r b sz hb hc ↦ ?_]
  · exact hn
  have := hwf.mapped r b sz hb (p.toNat - b.toNat) (by omega)
  rw [← Env.addr_in_ro hwf hb hc.1, Option.isNone_iff_eq_none.mp hn] at this
  cases this

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData}

/-- **An input's byte**: in none of the stack arguments, the result and the `ProverState`'s regions, none of the
runtime's, off the stack, data memory. -/
theorem pre_input (h : BalanceInputs rt S σ0 a m0) {p : BitVec 64} (hp : a.inputs p) :
    ¬InRegions (preRs m0 a) p ∧ ¬σ0.own p ∧ ¬scratchRet m0 S p ∧ (m0.dmem.get? p).isSome := h.apart p hp

omit [Kraken.Labels] in
/-- No byte is in the scratches of no thread. -/
theorem no_scratch {sc : Scratches} {p : BitVec 64} : ¬InRegions (sc.regions 0) p := fun ⟨_, hr, _⟩ ↦ by
  simp [Scratches.regions] at hr

/-- **A byte is not outer memory** when it is none of the runtime's and of the `ProverState`'s, off the stack and data
memory at the entry. -/
theorem not_out_of {p : BitVec 64} (hown : ¬σ0.own p)
    (hps : ¬InRegions (a.ps.regions (BitVec.ofNat 64 (stackArg m0 8))) p) (hret : ¬scratchRet m0 S p)
    (hmap : (m0.dmem.get? p).isSome) : ¬Quiet σ0 S a m0 p := by
  have hS : ∀ n ≤ S + 8, ¬InRange (rspOf m0 - BitVec.ofNat 64 S) n p := fun n hn hi =>
    hret (Nat.lt_of_lt_of_le hi hn)
  have hu : ¬(m0.dmem.get? p).isNone := fun hu => by
    rw [Option.isNone_iff_eq_none] at hu; rw [hu] at hmap; cases hmap
  rintro (ho | hi | ⟨hd | hd, -⟩)
  · exact hown ho
  · exact hS _ (by omega) hi
  swap
  · exact hps hd
  · rcases hd with hs | ho | hn | (⟨h2, -⟩ | ⟨h2, -⟩) | (⟨i, hi, -⟩ | ho | hn)
    · exact hS _ (by omega) hs
    · exact hown ho
    · exact hu hn
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd hi (Nat.not_lt_zero _)
    · exact hown ho
    · exact hu hn

/-- **An input is not outer memory.** -/
theorem input_not_out (h : BalanceInputs rt S σ0 a m0) {p : BitVec 64} (hp : a.inputs p) :
    ¬Quiet σ0 S a m0 p := by
  obtain ⟨hrs, hown, hret, hmap⟩ := pre_input h hp
  exact not_out_of hown (fun ⟨r, hr, hq⟩ =>
    hrs ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hq⟩) hret hmap

/-- The tables' regions are apart from the regions before them. -/
theorem tables_apart (h : BalanceInputs rt S σ0 a m0) {x y : BitVec 64 × Nat}
    (hx : x ∈ preRs m0 a ++ balanceBlocks m0 a)
    (hy : y ∈ ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.balanceRodata) : Apart x.1 x.2 y.1 y.2 :=
  (h.regionsRo).cross' hx hy

/-- **A range off the entry's stack is off a callee's**, entered at the frame's base. -/
theorem offStack_callee (h : BalanceEntry rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {b : BitVec 64} {n : Nat} (ho : OffStack m0 S b n) :
    OffStack d Sr b n := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  refine ⟨ho.1, ?_⟩
  have h2 := ho.2
  unfold Apart at h2 ⊢
  rw [hd, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  rw [toNat_sub_ofNat hS0] at h2
  omega

/-- **A range off the entry's stack is apart from a frame slot** below the return address. -/
theorem offStack_slot (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S) {b : BitVec 64} {n : Nat}
    (ho : OffStack m0 S b n) {o w : Nat} (how : o + w ≤ fsz + 8) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) w := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have h2 := ho.2
  unfold Apart at h2 ⊢
  rw [toNat_sub_ofNat hS0] at h2
  rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  omega

/-- Across an edge whose ghosts `σ` do not rebind the arguments', they stay the start's. -/
theorem ArgsG.gOf {g : Nat → BitVec 64} {m0 : MachineData} (h : ArgsG g m0) {σ : List (Nat × Sym)} {c : Cut}
    {d : MachineData} {ret : BitVec 64} (hσ : ∀ k < 8, sv σ (23 + k) = .var (23 + k)) :
    ArgsG (gOf σ (c.env g d ret)) m0 := fun k hk => by
  show (sv σ (23 + k)).eval _ = _
  rw [hσ k hk]
  exact h k hk

theorem c0_regions (m0 : MachineData) : c0.regions (startG m0) = startRegions m0 := rfl

/-- The runtime at the entry, whose own state the invariant holds of (`hi`). -/
theorem rtAt_entry (h : BalanceEntry rt S σ0 a m0) (hi : rt.Inv σ0 m0.dmem) : RtAt rt σ0 m0 σ0 m0 :=
  ⟨hi, ⟨(pre_rt h).2.2.1, (pre_rt h).2.2.2.2.1, rfl, rfl⟩,
      fun _ h => .inl h⟩

omit [Kraken.Labels] in
/-- `PsKept` at the entry. -/
theorem psKept_entry : PsKept σ0 m0 a σ0 m0 :=
  ⟨fun _ h => h, fun _ _ => rfl, HoleKept.refl _, fun _ hb hn => absurd hb hn⟩

omit [Kraken.Labels] in
/-- **`PsKept` across a change of memory** outside the `ProverState` that leaves the hole alone, the live blocks kept
and each other one new. -/
theorem PsKept.frame {σ σ' : RtState} {d d' : MachineData} (hk : PsKept σ0 m0 a σ d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ p, InRegions (psRegs m0 a) p → ¬R p)
    (hl : ∀ b ∈ σ.live, b ∈ σ'.live) (hh : HoleKept d d')
    (hn : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ x, InRange b.1 b.2 x → σ0.own x ∨ Unm m0 x) : PsKept σ0 m0 a σ' d' :=
  ⟨fun b hb => hl b (hk.1 b hb), fun p hp => (hs p (hR p hp)).trans (hk.2.1 p hp), hk.2.2.1.trans hh,
    fun b hb hb0 => (hn b hb).elim (fun hb => hk.2.2.2 b hb hb0) id⟩

/-- **`PsKept` across a call into the runtime** (`RtPost`, the runtime at `σ`), entered at the frame's base with `Sr`
bytes of stack, its gift `G` none of the `ProverState`'s, the live blocks kept. -/
theorem PsKept.rtCall (h : BalanceEntry rt S σ0 a m0) {Sr : Nat} (hSr : Sr + fsz ≤ S)
    {σ σ' : RtState} {d d' : MachineData} (hk : PsKept σ0 m0 a σ d) (hrt : RtAt rt σ0 m0 σ d)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d d')
    (hG : ∀ p, InRegions (psRegs m0 a) p → ¬G p) (hl : ∀ b ∈ σ.live, b ∈ σ'.live) (hkd : KeptRel (rtRel σ0.own)
      m0.dmem d.dmem) (hh : HoleKept d d')
    (hn : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ x, InRange b.1 b.2 x → σ0.own x ∨ Unm m0 x) :
    PsKept σ0 m0 a σ' d' := by
  refine hk.frame hpost.2.2.2.1 (fun p hp hc => ?_) hl hh hn
  rcases hc with ho | hsc | hg | hu
  · exact ps_not_own h hrt hp ho
  · exact (ps_facts h hp).2.1 (scratch_below h hSr hd hsc).1
  · exact hG p hp hg
  · have := hkd.getRt (ps_facts h hp).1 (ps_facts h hp).2.2
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The function's start is at `c0`**: from `BalanceEntry` with at least the frame's bytes of stack, at the
function's address (`c0.i = 0` of code placed at `k`), entered from `m0` with `fsz = 2464`, the ghosts `startG m0`,
any facts `P` that hold at the start. -/
theorem start_at (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S)
    (hP : P (startG m0) m0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c0 P (startG m0) ⟨m0, Host.addrOf (k + c0.i)⟩ (rtRel σ0.own) := by
  obtain ⟨hf, hpw⟩ := start_facts h hS
  obtain ⟨hgot, -⟩ := pre_got h
  obtain ⟨-, hrt, -, h72, hmapA, -⟩ := pre_frame h
  have hS0 : S ≤ (rspOf m0).toNat := hrt.1.1
  have hstk := hrt.1.2.2
  have hlo : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := toNat_sub_ofNat hS0
  have hlf : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
  have hargs : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hreg : (c0.envAt k (startG m0) m0).regions = startRegions m0 := rfl
  have hwf : (c0.envAt k (startG m0) m0).WFRo := by
    refine wfro_of (fun x hx => ?_) (fun x hx => ?_) (by rw [hreg]; exact hpw)
    · rw [hreg] at hx; exact (hf x hx).1
    · rw [hreg] at hx; exact (hf x hx).2.1
  have hb : startG m0 17 + BitVec.ofNat 64 fsz = rspOf m0 := by
    rw [startG_low (by decide)]
    exact BitVec.sub_add_cancel _ _
  have hmap : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    rw [addr_eq (b := rspOf m0 - BitVec.ofNat 64 S) (j := S + i) (by omega) (by omega) (by rw [hlo]; omega)]
    exact hstk _ (by omega)
  have hfix : Fixed m0 fsz (startG m0) :=
    ⟨fun r => (startG_low (by cases r <;> decide)).trans (fixedG_reg m0 fsz r), startG_low (by decide), hb⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => ?_)
    (fun p hp => (by rw [show c0.aliases = [] from rfl] at hp; cases hp))
    (fun p hp => (by rw [show c0.vregs = [] from rfl] at hp; cases hp))
    (fun p hp => (by rw [show c0.bounds = [] from rfl] at hp; cases hp)), Kept.toRel (Kept.refl _),
    SameOutside.refl _ _, fun r b n hr _ => (hf _ (List.mem_of_getElem? (c0_regions m0 ▸ hr))).2.2 |> fun h i hi =>
        (h i hi).2 _ _ _ _,
    fun r hr => (by rw [show c0.born = [] from rfl] at hr; cases hr), hP⟩
  · -- the registers: RSP the frame's top, RDI the result, the others their values
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    dsimp only
    by_cases hr : r = .rsp
    · subst hr
      show rspOf m0 = (Sym.ptr 0 (fsz : Int)).eval _
      rw [eval_ptr (sz := fsz + 72) rfl fsz, hb]
    by_cases hd : r = .rdi
    · subst hd
      show m0.regs.get64 .rdi = (Sym.ptr 1 ((0 : Nat) : Int)).eval _
      rw [eval_ptr (sz := 120) rfl 0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    have hne : (r == Reg64.rsp) = false := by cases r <;> first | exact absurd rfl hr | rfl
    have hnone : findVar r.idx ([(5, 120)] ++ List.mapIdx (fun j q => (18 + j, q.2)) (gotLabs gotSyms)) = none := by
      cases r <;> first | exact absurd rfl hr | exact absurd rfl hd | rfl
    simp only [hne, Bool.false_eq_true, ite_false]
    split
    · rename_i j hj
      rw [hnone] at hj
      cases hj
    show m0.regs.get64 r = startG m0 r.idx
    rw [startG_low (by cases r <;> decide)]
    exact (fixedG_reg m0 fsz r).symm
  · -- the words: the return address, the GOT slots', the stack arguments'
    simp only [c0, Cut2.entryGot, Cut2.entry, List.mem_cons, List.mem_append] at hw
    rcases hw with (rfl | hw) | hw
    · show m0.dmem.get? (startG m0 17 + BitVec.ofNat 64 (fsz + i)) = some (byteOf (startG m0 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb, hfix.ret]
      exact get?_of_word hmap hi
    · simp only [gotWords, gotSyms, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      have hs : ∀ l ∈ gotSyms, ∀ i < 8, m0.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
          some (byteOf (Kraken.Labels.label! l).toBitVec i) := fun l hl i hi => by
        rw [Nat.zero_add]; exact hgot.byte hl hi
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hs "malloc" (by decide) i hi
      · exact hs "free" (by decide) i hi
      · exact hs "memcpy" (by decide) i hi
      · exact hs "memset" (by decide) i hi
      · exact hs "syscall" (by decide) i hi
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj8 := List.mem_range.mp hj
      replace hi : i < 8 := hi
      show m0.dmem.get? (startG m0 17 + BitVec.ofNat 64 (fsz + 8 + 8 * j + i)) =
        some (byteOf (startG m0 (23 + j)) i)
      have hm8 : Mapped m0.dmem (off (rspOf m0) 8 + BitVec.ofNat 64 (8 * j)) 8 := fun t ht => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hmapA _ (by omega)
      rw [startG_arg hj8, startG_low (by decide),
        addr_eq (b := off (rspOf m0) 8 + BitVec.ofNat 64 (8 * j)) (j := i) (by rw [fixedG_17]; omega)
          (by rw [toNat_add_ofNat _ _ (by omega), hargs]; omega)
          (by rw [fixedG_17, toNat_add_ofNat _ _ (by omega), hargs, hlf]; omega)]
      exact get?_of_word hm8 hi
  · -- the labels: the GOT slots'
    simp only [c0, Cut2.entryGot, Cut2.entry, gotLabs, gotSyms, List.map_cons, List.map_nil,
      List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl
where
  fixedG_17 {m0 : MachineData} : (fixedG m0 fsz 17).toNat = (rspOf m0 - BitVec.ofNat 64 fsz).toNat := rfl

/-- **A call into the runtime from a cut**, entered at the frame's base with `Sr` bytes of stack, the runtime at
`σ`: its effect (`CallEff`), when each byte of the cut's regions is none of the runtime's and is the frame's or off
the entry's stack, and the gift `G` is outer memory or was not data memory. -/
theorem rt_call_eff (h : BalanceEntry rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) H c P g st (rtRel σ0.own)) (h0 : c.rs[0]? = some (17, fsz + 72)) {st1 :
      MachineState}
    (hd : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz) (hk1 : Kept st.data.dmem st1.data.dmem)
    {σ σ' : RtState} (hrt : RtAt rt σ0 m0 σ st1.data) {G : BitVec 64 → Prop} {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' G st1.data d2) (hG : ∀ p, G p → Quiet σ0 S a m0 p ∨ Unm m0 p)
    (hGr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬G (b + BitVec.ofNat 64 i))
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} :
    CallEff (c.envAt k g st.data) (Quiet σ0 S a m0) m0 B g' p clim
      (fun q => σ.own q ∨ scratch st1.data Sr q ∨ G q ∨ (st1.data.dmem.get? q).isNone) st1.data d2 (rtRel σ0.own) := by
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  refine CallEff.of_rt hpost hk0 hrt.2.2 (fun q hq => .inl (.inl hq))
    (fun q hq => .inl (callee_out h hSr hd hq)) hG
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi hc => ?_
  obtain ⟨hno, hst⟩ := hreg r b n hr i hi
  rcases hc with hc | hc | hc
  · exact hno hc
  · obtain ⟨hs, hlt⟩ := scratch_below h hSr hd hc
    rcases hst with rfl | hst
    · rw [region0 hA h0, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨hS0, hS1⟩ := stack_facts h
      have hfz : fsz = 2464 := rfl
      rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hlt
      omega
    · exact hst hs
  · exact hGr r b n hr i hi hc

/-- **The runtime across a leaf that writes only the frame below the return address.** -/
theorem rtAt_leaf {rel : Option (BitVec 64 → Prop)} (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) H c P g st rel) (h0 : c.rs[0]? = some (17, fsz + 72)) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, fsz)] = true)
    {σ : RtState} (hrt : RtAt rt σ0 m0 σ st.data) : RtAt rt σ0 m0 σ st'.data :=
  hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf)
    (fun p hp => by
      obtain ⟨-, hm0, hn⟩ := frame_lim h hS hA h0 hp
      exact entry_not_own hrt hm0 hn)
    fun l hl i hi hp => (pre_rt h).2.2.2.2.2 l hl i hi (frame_lim h hS hA h0 hp).1

/-- **A byte off the entry's stack is kept by a leaf** that writes only the frame below the return address. -/
theorem leaf_kept {rel : Option (BitVec 64 → Prop)} (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) H c P g st rel) (h0 : c.rs[0]? = some (17, fsz + 72))
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy [(0, 0, fsz)] = true) {p : BitVec 64} (hret : ¬scratchRet m0 S p) :
    st1.data.dmem.get? p = st.data.dmem.get? p :=
  hm.sameOutside_within hA.wf hw p fun hp => hret (frame_lim h hS hA h0 hp).1

/-- **A byte is as at the entry** at a cut whose regions begin with the start's and whose dirty ranges lie in the
frame, the result or a born region, when it is neither the stack arguments' nor the result's, none of the runtime's,
off the stack, not outer memory and data memory at the entry. -/
theorem byte_kept {rel : Option (BitVec 64 → Prop)} (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c P g st rel) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) {p : BitVec 64}
    (hreg : ¬InRegions [(off (rspOf m0) 8, 64), (reg m0 .rdi, 120)] p) (hown : ¬σ0.own p)
    (hret : ¬scratchRet m0 S p) (hout : ¬Quiet σ0 S a m0 p) (hmap : (m0.dmem.get? p).isSome) :
    st.data.dmem.get? p = m0.dmem.get? p := by
  have hnu : ¬Unm m0 p := fun hu => by
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none] at hu
    rw [hu] at hmap
    cases hmap
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  refine hA.frame p fun hx => ?_
  rcases hx with ⟨q, hq, b, sz, hb, h1, h2⟩ | hx | hx | hx
  · rcases hd q hq with ⟨h0, hq2⟩ | ⟨h0, hq2⟩ | ⟨hborn, j, n, hj, hq2⟩
    · rw [show (c.envAt k g st.data).regions = c.regions g from rfl, h0, regions_rsF hA hrs hl (by decide)] at hb
      simp only [startRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
      by_cases hlt : p.toNat < (rspOf m0).toNat + 8
      · refine hret ?_
        unfold scratchRet
        rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
          ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
        omega
      · refine hreg ⟨_, List.mem_cons_self, ?_⟩
        rw [inRange_iff (by unfold off; rw [toNat_add_ofNat _ _ (by omega)]; omega)]
        unfold off
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
    · rw [show (c.envAt k g st.data).regions = c.regions g from rfl, h0, regions_rsF hA hrs hl (by decide)] at hb
      simp only [startRegions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine hreg ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      have := hA.wf.noWrap 1 _ _ (by rw [show (c.envAt k g st.data).regions = c.regions g from rfl,
        regions_rsF hA hrs hl (by decide)]; rfl)
      rw [inRange_iff this]
      omega
    · have hb' : (c.regions g)[q.1]? = some (g j, n) := by rw [Cut.regions_get, hj]; rfl
      rw [show (c.envAt k g st.data).regions = c.regions g from rfl, hb'] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g j) (a := p) (n := n) (by omega) (by omega)
      rcases hA.born q.1 hborn _ _ hb' i hi with ho | hu
      · exact hout ho
      · exact hnu (by unfold Unm; rw [hu]; rfl)
  · rcases hx with ho | hu
    · exact hown ho
    · exact hnu hu
  · exact hout hx
  · exact hnu hx

/-- **An input is as at the entry** at a cut whose regions begin with the start's and whose dirty ranges lie in the
frame, the result or a born region: the inputs are none of these, of the heap part, nor outer memory. -/
theorem input_kept {rel : Option (BitVec 64 → Prop)} (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c P g st rel) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) {p : BitVec 64} (hp : a.inputs p) :
    st.data.dmem.get? p = m0.dmem.get? p := by
  obtain ⟨hreg, hown, hret, hmap⟩ := pre_input h hp
  refine byte_kept h.toBalanceEntry hS hA hrs hl hd (fun ⟨r, hr, hq⟩ => hreg ⟨r, ?_, hq⟩) hown hret (input_not_out h
      hp) hmap
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **`PsKept` across a leaf that writes only the frame below the return address.** -/
theorem PsKept.leaf (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) H c P g st (rtRel σ0.own)) (h0 : c.rs[0]? = some (17, fsz + 72))
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy [(0, 0, fsz)] = true) {σ : RtState} (hk : PsKept σ0 m0 a σ st.data) :
    PsKept σ0 m0 a σ st1.data :=
  ⟨hk.1, fun p hp => (leaf_kept h hS hA h0 hm hw (ps_facts h hp).2.1).trans (hk.2.1 p hp),
    hk.2.2.1.trans (leaf_hole hm hA.wf rfl), hk.2.2.2⟩

end

end

end ProverAsm.Bus.X64.Balance
