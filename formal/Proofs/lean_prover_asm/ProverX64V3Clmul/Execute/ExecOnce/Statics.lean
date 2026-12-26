module

public import ProverX64V3Clmul.Execute.ExecOnce.Image
public import ProverX64V3Clmul.Execute.ExecOnce.Format
public import Bridge.ProverAsm.Statement.Runtime.Env

/-!
# The read-only data `segments::run` reads, as `execute_once` carries them

`ExecOnceStatics σ d stk objs` is `execute_once`'s analogue of `start`'s `StartStatics`: the image's
read-only data that `segments::run` and its callees read (`SegRunImage`), and where they lie. Each
region of `segRunImageRegions` is data memory, does not wrap around, is apart from the GOT slots,
is none of the runtime's, and is `Apart` from the stack `stk`, the caller's objects `objs`, every
live block and `TABLE`. It also holds `execute_once`'s own read-only data (`ExecOnceRo`, the regions
`execOnceRoRegions`: the "given twice" template, the key `DBG_PROF` that `std::env::var` looks up and
`.LCPI475_0`), with the same placement facts. `execute_once`'s
contract is to take it the way `StartPre` takes
`StartStatics`. Its proof carries the data to `segments::run`'s call by `ExecOnceStatics.frame`,
and `SegRunPlaced.of_statics` (`ExecOnce/Placed.lean`) turns them into `segments::run`'s
`SegRunImage` and `SegRunPlaced` there.

- `RegionIn r r'`: the range `r` lies inside `r'`; `apart_regionIn`: apart from `r'`, apart from
  `r`.
- `ExecOnceStatics.frame`: kept in memory that keeps the mapped bytes mapped and agrees on the
  regions (`staticRegions`: the image's and `execute_once`'s own), the runtime owning nothing new
  there, every new live block apart from the regions, a smaller stack, and each new object inside
  the old stack, an old object, or apart from the regions.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan ExecError PlanWF WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)

@[expose] public section

/-- The range `r` lies inside the range `r'`. -/
def RegionIn (r r' : Region) : Prop :=
  r'.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ r'.1.toNat + r'.2

/-- A range apart from `r'` is apart from a range inside it. -/
theorem apart_regionIn {a : BitVec 64} {n : Nat} {r r' : Region} (h : Apart a n r'.1 r'.2)
    (hw : RegionIn r r') : Apart a n r.1 r.2 := by
  unfold Apart at h ⊢
  unfold RegionIn at hw
  omega

/-- The key `DBG_PROF`'s 8 bytes, `std::env::var`'s argument at directive 1188 (`EnvVarDbgProfSpec`). -/
def dbgProfKeyLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.456"

/-- `execute_once`'s 16-byte constant `(0, -1)`, `.rodata.cst16`: `Plan::new`'s insert into `stream_of`
reads it by an aligned move at directive 754. -/
def insertPoolLabel : Label := ".LCPI475_0"

/-- Its bytes. -/
def insertPoolBytes : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]

/-- The two constants of `Plan::new`'s closure (`PlanConsts`) that `segments::run` does not read: `.LCPI557_0`, by which
the names' `next` lowers `growth_left` and raises `items`, and `.LCPI273_0`, sixteen `DELETED` bytes, which the names'
`reserve_rehash` reads. -/
def planPools : List (Label × List UInt8) :=
  [(".LCPI557_0", List.replicate 8 0 ++ List.replicate 8 HashTable.ctrlEmpty),
    (".LCPI273_0", List.replicate 16 HashTable.ctrlDeleted)]

/-- What `Plan::new`'s closure reads of the image (`planConstRegions`): hashbrown's empty table and its static empty
group, which `segments::run` reads too, and `planPools`. -/
def planRegions [Kraken.Labels] : List Region :=
  [(addrOf SegRun.Args.emptyTableLabel, 32), (addrOf SegRun.Args.emptyGroupLabel, 16), (addrOf ".LCPI557_0", 16),
    (addrOf ".LCPI273_0", 16)]

/-- `execute_once`'s own read-only data: the "given twice" template (`format_inner`'s, `Fmt0`), the
key `DBG_PROF`, the constant `.LCPI475_0` and `planPools`. -/
def execOnceRoRegions [Kraken.Labels] : List Region :=
  [(addrOf twiceTemplateLabel, twiceTemplateBytes.length), (addrOf dbgProfKeyLabel, dbgProfKey.length),
    (addrOf insertPoolLabel, insertPoolBytes.length), (addrOf ".LCPI557_0", 16), (addrOf ".LCPI273_0", 16)]

/-- `planPools` are among them. -/
theorem planPool_ro [Kraken.Labels] {p : Label × List UInt8} (hp : p ∈ planPools) :
    (addrOf p.1, p.2.length) ∈ execOnceRoRegions := by
  simp only [planPools, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [execOnceRoRegions]

/-- Every region the statics place: the image's and `execute_once`'s own. -/
def staticRegions [Kraken.Labels] : List Region := segRunImageRegions ++ execOnceRoRegions

/-- **`execute_once`'s own read-only data, where they lie**: the template's, the key's and the constant's
bytes, the constant 16-aligned (an aligned move reads it); `Plan::new`'s constants (`planPools`), 16-aligned, what
its closure reads pairwise apart (`planRegions`); each region of `execOnceRoRegions` not wrapping around, none of the
runtime's, apart from the stack, the objects and every live block. -/
structure ExecOnceRo [Kraken.Labels] (σ : RtState) (d : DataMem) (stk : Region) (objs : List Region) :
    Prop where
  tmpl : BytesAt d (addrOf twiceTemplateLabel) twiceTemplateBytes
  key : BytesAt d (addrOf dbgProfKeyLabel) dbgProfKey
  /-- `.LCPI475_0`, from the image (`execOnceRo_of_entry`, `EntryStatics.lean`). -/
  pool : BytesAt d (addrOf insertPoolLabel) insertPoolBytes ∧ (addrOf insertPoolLabel).toNat % 16 = 0
  plan : HashTable.PoolsAt d planPools
  planDisj : Disjoint planRegions
  noWrap : ∀ r ∈ execOnceRoRegions, NoWrap r.1 r.2
  notOwned : NotOwned σ execOnceRoRegions
  offStack : ∀ r ∈ execOnceRoRegions, Apart r.1 r.2 stk.1 stk.2
  offObjs : ∀ r ∈ execOnceRoRegions, ∀ o ∈ objs, Apart r.1 r.2 o.1 o.2
  offLive : ∀ r ∈ execOnceRoRegions, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2

/-- **`__errno_location`'s GOT slot in place**: data memory that does not wrap around, off the stack `stk` and
off `TABLE`. -/
def ErrnoSlotAt [Kraken.Labels] (d : DataMem) (stk : Region) : Prop :=
  Mapped d (gotAddr "__errno_location") 8 ∧ NoWrap (gotAddr "__errno_location") 8 ∧
    Apart (gotAddr "__errno_location") 8 stk.1 stk.2 ∧
    Apart (addrOf tableLabel) tableBytes (gotAddr "__errno_location") 8

/-- **The read-only data `segments::run` reads, where they lie**, the runtime at `σ`, the stack
`stk`, the caller's objects `objs`: what they hold (`SegRunImage`), and each region of
`segRunImageRegions` data memory, not wrapping around, apart from the GOT slots, none of the
runtime's, apart from the stack, the objects, every live block and `TABLE`. And the GOT slot of
`__errno_location`, which `Once::call` loads (`ErrnoSlotAt`). Producer: the loaded image's GOT
(`OnceErrnoSlot.of_loader`). -/
structure ExecOnceStatics [Host] (σ : RtState) (d : DataMem) (stk : Region) (objs : List Region) :
    Prop where
  image : SegRunImage d
  mapped : ∀ r ∈ segRunImageRegions, Mapped d r.1 r.2
  noWrap : ∀ r ∈ segRunImageRegions, NoWrap r.1 r.2
  got : ∀ r ∈ segRunImageRegions, GotApart r.1 r.2
  notOwned : NotOwned σ segRunImageRegions
  offStack : ∀ r ∈ segRunImageRegions, Apart r.1 r.2 stk.1 stk.2
  offObjs : ∀ r ∈ segRunImageRegions, ∀ o ∈ objs, Apart r.1 r.2 o.1 o.2
  offLive : ∀ r ∈ segRunImageRegions, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2
  offTable : ∀ r ∈ segRunImageRegions, Apart r.1 r.2 (addrOf tableLabel) tableBytes
  errno : ErrnoSlotAt d stk
  ro : ExecOnceRo σ d stk objs

/-- The `i`th byte of a range that does not wrap around is in it. -/
theorem inRange_of_lt {a : BitVec 64} {n i : Nat} (_ : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  show ((a + BitVec.ofNat 64 i) - a).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- **The data kept**: from `d` to memory `d'` that keeps the mapped bytes mapped and agrees on
the regions; from the runtime at `σ` to `σ'`, owning nothing new in the regions, each new live
block apart from them; to a stack `stk'` inside `stk` and objects `objs'`, each inside `stk`, one of
`objs`, or apart from the regions. -/
theorem ExecOnceStatics.frame [Host] {σ σ' : RtState} {d d' : DataMem} {stk stk' : Region}
    {objs objs' : List Region} (h : ExecOnceStatics σ d stk objs) (hk : Kept d d')
    (hd : ∀ p, InRegions staticRegions p → d'.get? p = d.get? p)
    (hown : ∀ p, σ'.own p → σ.own p ∨ ¬ InRegions staticRegions p)
    (hlive : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ r ∈ staticRegions, Apart r.1 r.2 b.1 b.2)
    (hstk : RegionIn stk' stk)
    (hobj : ∀ o ∈ objs', RegionIn o stk ∨ o ∈ objs ∨
      ∀ r ∈ staticRegions, Apart r.1 r.2 o.1 o.2) :
    ExecOnceStatics σ' d' stk' objs' := by
  have mI : ∀ {r}, r ∈ segRunImageRegions → r ∈ staticRegions := List.mem_append_left _
  have mR : ∀ {r}, r ∈ execOnceRoRegions → r ∈ staticRegions := List.mem_append_right _
  have iI : ∀ {p}, InRegions segRunImageRegions p → InRegions staticRegions p :=
    fun ⟨r, hr, hq⟩ ↦ ⟨r, mI hr, hq⟩
  have iR : ∀ {p}, InRegions execOnceRoRegions p → InRegions staticRegions p :=
    fun ⟨r, hr, hq⟩ ↦ ⟨r, mR hr, hq⟩
  have tnw := h.ro.noWrap _ List.mem_cons_self
  have knw := h.ro.noWrap _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have pm : (addrOf insertPoolLabel, insertPoolBytes.length) ∈ execOnceRoRegions :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine
    { image := h.image.of_agree hk fun p hp ↦ hd p (iI hp)
      mapped := fun r hr i hi ↦ hk _ (h.mapped r hr i hi)
      noWrap := h.noWrap
      got := h.got
      notOwned := fun p hp ho ↦ (hown p ho).elim (h.notOwned p hp) fun hn ↦ hn (iI hp)
      offStack := fun r hr ↦ apart_regionIn (h.offStack r hr) hstk
      offObjs := fun r hr o ho ↦ by
        rcases hobj o ho with hw | ho' | hap
        · exact apart_regionIn (h.offStack r hr) hw
        · exact h.offObjs r hr o ho'
        · exact hap r (mI hr)
      offLive := fun r hr b hb ↦ (hlive b hb).elim (h.offLive r hr b) fun hap ↦ hap r (mI hr)
      offTable := h.offTable
      errno := ⟨fun i hi ↦ hk _ (h.errno.1 i hi), h.errno.2.1, apart_regionIn h.errno.2.2.1 hstk,
        h.errno.2.2.2⟩
      ro :=
        { tmpl := fun i hi ↦ by
            rw [hd _ (iR ⟨_, List.mem_cons_self, inRange_of_lt tnw hi⟩)]
            exact h.ro.tmpl i hi
          key := fun i hi ↦ by
            rw [hd _ (iR ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, inRange_of_lt knw hi⟩)]
            exact h.ro.key i hi
          pool := ⟨fun i hi ↦ by
            rw [hd _ (iR ⟨_, pm, inRange_of_lt (h.ro.noWrap _ pm) hi⟩)]
            exact h.ro.pool.1 i hi, h.ro.pool.2⟩
          plan := fun p hp ↦ ⟨fun i hi ↦
            (hd _ (iR ⟨_, planPool_ro hp, inRange_of_lt (h.ro.noWrap _ (planPool_ro hp)) hi⟩)).trans
              ((h.ro.plan p hp).1 i hi), (h.ro.plan p hp).2⟩
          planDisj := h.ro.planDisj
          noWrap := h.ro.noWrap
          notOwned := fun p hp ho ↦ (hown p ho).elim (h.ro.notOwned p hp) fun hn ↦ hn (iR hp)
          offStack := fun r hr ↦ apart_regionIn (h.ro.offStack r hr) hstk
          offObjs := fun r hr o ho ↦ by
            rcases hobj o ho with hw | ho' | hap
            · exact apart_regionIn (h.ro.offStack r hr) hw
            · exact h.ro.offObjs r hr o ho'
            · exact hap r (mR hr)
          offLive := fun r hr b hb ↦
            (hlive b hb).elim (h.ro.offLive r hr b) fun hap ↦ hap r (mR hr) } }

end

end ProverX64V3Clmul.Execute.ExecOnce
