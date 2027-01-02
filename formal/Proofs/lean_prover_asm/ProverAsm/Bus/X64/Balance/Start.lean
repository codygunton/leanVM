module

public import ProverAsm.Bus.X64.Balance.Kit
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `leaf::prove_balance`: the entry's regions

From `BalanceEntry`: the regions of every cut's frame (`startRegions`) are data memory, do not wrap, are pairwise apart
and hold no outer memory (`start_facts`), none of them is the runtime's or on the stack but the frame
(`start_regions_ok`), and a block the runtime handed out is apart from them (`new_apart`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

section
variable [Kraken.Labels]

/-- The ghosts at the entry `m0`: `entryG`'s, the stack arguments' words from 23. -/
def startG (m0 : MachineData) (j : Nat) : BitVec 64 :=
  if 23 ≤ j ∧ j < 31 then word m0.dmem (off (rspOf m0) (8 * (j - 22))) else entryG m0 fsz (gotLabs gotSyms) j

/-- The stack arguments' ghosts (23 to 30) are the start's: the arguments' words at the entry. -/
def ArgsG (g : Nat → BitVec 64) (m0 : MachineData) : Prop := ∀ k < 8, g (23 + k) = startG m0 (23 + k)

theorem startG_low {m0 : MachineData} {j : Nat} (hj : j < 18) : startG m0 j = fixedG m0 fsz j := by
  unfold startG entryG
  split
  · omega
  · split
    · omega
    · rfl

theorem startG_arg {m0 : MachineData} {k : Nat} (hk : k < 8) :
    startG m0 (23 + k) = word m0.dmem (off (rspOf m0) 8 + BitVec.ofNat 64 (8 * k)) := by
  unfold startG
  split
  · rw [show 8 * (23 + k - 22) = 8 + 8 * k by omega]
    simp only [off, BitVec.ofNat_add, BitVec.add_assoc]
  · omega

/-- **A stack argument's ghost** is the argument: its word at the entry. -/
theorem arg_toNat {m0 : MachineData} (hmap : Mapped m0.dmem (off (rspOf m0) 8) 64) {k : Nat} (hk : k < 8) :
    (startG m0 (23 + k)).toNat = stackArg m0 (k + 1) := by
  have hm8 : Mapped m0.dmem (off (rspOf m0) 8 + BitVec.ofNat 64 (8 * k)) 8 := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hmap _ (by omega)
  have hw := wordAt_of_digits (d := m0.dmem) (a := off (rspOf m0) 8 + BitVec.ofNat 64 (8 * k)) (n := 8)
    (v := (word m0.dmem (off (rspOf m0) 8 + BitVec.ofNat 64 (8 * k))).toNat)
    (by rw [show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num]; exact BitVec.isLt _) fun i hi => by
      rw [get?_of_word hm8 hi, byteOf, Nat.pow_mul]
  rw [startG_arg hk, ← hw.2, stackArg, off, off, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 + 8 * k = 8 * (k + 1) by omega]

end

/-- Two addresses with the same value, neither sum wrapping. -/
theorem addr_eq {a b : BitVec 64} {i j : Nat} (ha : a.toNat + i < 2 ^ 64) (hb : b.toNat + j < 2 ^ 64)
    (h : a.toNat + i = b.toNat + j) : a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ ha, toNat_add_ofNat _ _ hb, h]

/-- An address at or past `b` is `b` plus its distance. -/
theorem eq_add_dist {b p : BitVec 64} (h : b.toNat ≤ p.toNat) : p = b + BitVec.ofNat 64 (p.toNat - b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by have := p.isLt; omega)]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- `Regions` of a prefix of the regions. -/
theorem regions_left {σ : RtState} {m : MachineData} {S : Nat} {l1 l2 : List (BitVec 64 × Nat)}
    (h : Regions σ m S (l1 ++ l2)) : Regions σ m S l1 :=
  ⟨fun r hr => h.1 r (List.mem_append_left _ hr), (List.pairwise_append.mp h.2).1⟩

/-- What the start needs of `BalanceEntry`. -/
theorem pre_frame (h : BalanceEntry rt S σ0 a m0) :
    m0.df = false ∧ RtPre (looseRt rt) S σ0 m0 ∧ Mapped m0.dmem (reg m0 .rdi) 120 ∧ (rspOf m0).toNat + 72 ≤ 2 ^ 64 ∧
      Mapped m0.dmem (off (rspOf m0) 8) 64 ∧ Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) ::
        a.ps.regions (BitVec.ofNat 64 (stackArg m0 8))) :=
  ⟨h.df, h.rt, h.result, h.top, h.args, regions_left h.regions⟩

/-- The stack arguments' facts `Regions` gives. -/
theorem args_facts {rs : List (BitVec 64 × Nat)} (h : Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: rs)) :
    OffStack m0 S (off (rspOf m0) 8) 64 ∧ (∀ i < 64, ¬σ0.own (off (off (rspOf m0) 8) i)) ∧
      GotApart (off (rspOf m0) 8) 64 :=
  h.1 _ List.mem_cons_self

/-- The result's facts `Regions` gives. -/
theorem res_facts {rs : List (BitVec 64 × Nat)}
    (h : Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) :: rs)) :
    OffStack m0 S (reg m0 .rdi) 120 ∧ (∀ i < 120, ¬σ0.own (off (reg m0 .rdi) i)) ∧ GotApart (reg m0 .rdi) 120 :=
  h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The stack arguments are apart from the result. -/
theorem args_res {rs : List (BitVec 64 × Nat)}
    (h : Regions σ0 m0 S ((off (rspOf m0) 8, 64) :: (reg m0 .rdi, 120) :: rs)) :
    Apart (off (rspOf m0) 8) 64 (reg m0 .rdi) 120 :=
  (List.pairwise_cons.mp h.2).1 _ List.mem_cons_self

/-- The GOT slots of `gotSyms`, as the loader's, apart from the result and the stack arguments. -/
theorem pre_got (h : BalanceEntry rt S σ0 a m0) :
    GotAt m0 S [(reg m0 .rdi, 120), (off (rspOf m0) 8, 64)] gotSyms ∧
      ∀ l ∈ gotSyms, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, hrt, -, h72, -, hreg⟩ := pre_frame h
  obtain ⟨-, -, hgA⟩ := args_facts hreg
  obtain ⟨⟨hnwR, -⟩, -, hgR⟩ := res_facts hreg
  have hS0 : S ≤ (rspOf m0).toNat := hrt.1.1
  have hargs : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine hrt.gotAt (by decide) fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨hnwR, show 0 < 120 by decide, hgR⟩
  · exact ⟨by unfold NoWrap; rw [hargs]; omega, show 0 < 64 by decide, hgA⟩

/-- **The start's regions**: each does not wrap, is data memory and none of the outer memory; they are pairwise
apart. -/
theorem start_facts (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S) :
    (∀ x ∈ startRegions m0, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧
      ∀ i < x.2, ¬σ0.own (x.1 + BitVec.ofNat 64 i) ∧
        ∀ T pool wp sc, ¬Out σ0 S pool wp T sc a m0 (x.1 + BitVec.ofNat 64 i)) ∧
    (startRegions m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨hgot, hgown⟩ := pre_got h
  obtain ⟨-, hrt, hmapR, h72, hmapA, hreg⟩ := pre_frame h
  obtain ⟨-, hownA, -⟩ := args_facts hreg
  obtain ⟨⟨hnwR, hapR⟩, hownR, -⟩ := res_facts hreg
  have hAR := args_res hreg
  obtain ⟨⟨hS0, hS1, hstk⟩, -, -, hscr, -, -⟩ := hrt
  have hlo : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := toNat_sub_ofNat hS0
  have hlf : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
  have hargs : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  unfold Apart at hapR hAR
  rw [hlo] at hapR
  rw [hargs] at hAR
  unfold NoWrap at hnwR
  -- a byte of a start region, neither the runtime's nor below the frame, is not outer memory
  have hout : ∀ p : BitVec 64, ¬σ0.own p → ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - fsz) →
      InRegions (startRegions m0) p → ∀ T pool wp sc, ¬Out σ0 S pool wp T sc a m0 p := fun p ho hb hin T pool wp sc hp
          => by
    rcases hp with hp | hi | ⟨-, hn⟩
    · exact ho hp
    · exact hb (by rw [inRange_iff (by rw [hlo]; omega), hlo] at hi; omega)
    · exact hn hin
  refine ⟨fun x hx => ?_, ?_⟩
  · suffices key : NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2, ¬σ0.own (x.1 + BitVec.ofNat 64 i) ∧
        ¬((rspOf m0).toNat - S ≤ (x.1 + BitVec.ofNat 64 i).toNat ∧
          (x.1 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat - fsz) by
      refine ⟨key.1, key.2.1, fun i hi => ⟨(key.2.2 i hi).1,
        hout _ (key.2.2 i hi).1 (key.2.2 i hi).2 ⟨x, hx, ?_⟩⟩⟩
      have := key.1
      unfold NoWrap at this
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi
    have hout : ∀ p : BitVec 64, ¬σ0.own p → ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - fsz) →
        ¬σ0.own p ∧ ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - fsz) := fun _ a b => ⟨a, b⟩
    simp only [startRegions, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨l, hl, rfl⟩ <;> dsimp only
    · -- the frame
      have hp : ∀ i < fsz + 72, (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - fsz + i := fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hlf]
      refine ⟨by unfold NoWrap; rw [hlf]; omega, fun i hi => ?_, fun i hi => hout _ ?_ (by rw [hp i hi]; omega)⟩
      · by_cases hi8 : i < fsz + 8
        · rw [addr_eq (b := rspOf m0 - BitVec.ofNat 64 S) (j := S - fsz + i) (by omega) (by omega)
            (by rw [hlf, hlo]; omega)]
          exact hstk _ (by omega)
        · rw [addr_eq (b := off (rspOf m0) 8) (j := i - fsz - 8) (by omega) (by omega) (by rw [hlf, hargs]; omega)]
          exact hmapA _ (by omega)
      · by_cases hi8 : i < fsz + 8
        · exact hscr _ (by unfold scratchRet; rw [inRange_iff (by rw [hlo]; omega), hlo, hp i hi]; omega)
        · rw [addr_eq (b := off (rspOf m0) 8) (j := i - fsz - 8) (by omega) (by omega) (by rw [hlf, hargs]; omega)]
          exact hownA _ (by omega)
    · -- the result
      have hp : ∀ i < 120, (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i := fun i hi =>
        toNat_add_ofNat _ _ (by omega)
      exact ⟨hnwR, hmapR, fun i hi => hout _ (hownR i hi) (by rw [hp i hi]; omega)⟩
    · -- a GOT slot
      obtain ⟨-, hnw, hapS, -⟩ := hgot.1 l hl
      unfold Apart at hapS
      unfold NoWrap at hnw
      rw [hlo] at hapS
      exact ⟨hnw, hgot.mapped hl, fun i hi => hout _ (hgown l hl i hi)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega)⟩
  · simp only [startRegions, List.pairwise_cons, List.mem_cons, List.mem_map, forall_eq_or_imp,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.pairwise_map]
    refine ⟨⟨by unfold Apart; rw [hlf]; omega, fun l hl => ?_⟩, fun l hl => ?_, hgot.2.imp id⟩
    · obtain ⟨-, -, hapS, hap⟩ := hgot.1 l hl
      have hapA := hap _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only at hapA
      unfold Apart at hapS hapA ⊢
      rw [hlo] at hapS
      rw [hargs] at hapA
      rw [hlf]
      omega
    · obtain ⟨-, -, -, hap⟩ := hgot.1 l hl
      have hapR' := hap _ List.mem_cons_self
      dsimp only at hapR'
      unfold Apart at hapR' ⊢
      omega

/-- **The start's regions for a call**: none of the runtime's; the result and the GOT slots off the entry's stack. -/
theorem start_regions_ok (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (startRegions m0)[r]? = some (b, n) →
      ∀ i < n, ¬σ0.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
  intro r b n hr i hi
  have hx := (start_facts h hS).1 _ (List.mem_of_getElem? hr)
  refine ⟨(hx.2.2 i hi).1, ?_⟩
  obtain ⟨-, hrt, -, -, -, hreg⟩ := pre_frame h
  match r, hr with
  | 0, _ => exact .inl rfl
  | 1, hr =>
    simp only [startRegions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨⟨hnw, hap⟩, -, -⟩ := res_facts hreg
    have hS0 : S ≤ (rspOf m0).toNat := hrt.1.1
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [toNat_sub_ofNat hS0] at hap
    refine .inr fun hs => ?_
    unfold scratchRet at hs
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; have := hrt.1.2.1; omega), toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by omega)] at hs
    omega
  | j + 2, hr =>
    simp only [startRegions, List.getElem?_cons_succ, List.getElem?_map] at hr
    obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hl' : l ∈ gotSyms := List.mem_of_getElem? hl
    exact .inr (hrt.2.2.2.2.2 l (List.Sublist.subset (by decide) hl') i hi)

/-- The start's regions are nonempty. -/
theorem start_pos {x : BitVec 64 × Nat} (hx : x ∈ startRegions m0) : 0 < x.2 := by
  simp only [startRegions, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨l, -, rfl⟩ <;> simp

/-- **A block the runtime handed out is apart from the start's regions**: its bytes were the runtime's or not data
memory at the entry, theirs data memory and none of the runtime's. -/
theorem new_apart (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S) {σ1 : RtState} {d : MachineData}
    {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ1 d b n) (hn : 0 < n) {r : Nat} {b2 : BitVec 64} {n2 : Nat}
    (hr : (startRegions m0)[r]? = some (b2, n2)) : Apart b n b2 n2 := by
  have hx := (start_facts h hS).1 _ (List.mem_of_getElem? hr)
  have hn2 := start_pos (List.mem_of_getElem? hr)
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases (hb.2.2 i hi).1 with ho | hu
  · rw [hj'] at ho
    exact (hx.2.2 j hj).1 ho
  · rw [hj'] at hu
    have := hx.2.1 j hj
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

end

end ProverAsm.Bus.X64.Balance
