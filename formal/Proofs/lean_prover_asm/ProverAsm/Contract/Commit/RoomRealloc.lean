module

public import ProverAsm.Contract.Commit.Room
public import ProverAsm.Contract.Prove.HoldAlloc
import ProverAsm.Heavy

/-!
# `realloc` with room in the heap

`ReallocTo rt rt' Full S n`: `realloc` to `n` bytes from the runtime `rt` to one with less room, `rt'`. It fails only if
`Full` holds. `RoomsR` adds it to `Rooms`: `realloc` to `n` bytes takes `blockRoom n` of the room, as `malloc` does, and
`free` keeps the room that there is.

`PosixMemalignTo rt rt' Full S align n`: the same for `posix_memalign` of `n` bytes at the alignment `align`.
`RoomsM` adds it to `RoomsR`, with `alignedRoom n` of the room.

`MallocTo.hold`, `ReallocTo.hold`: the same between the runtimes that hold a set of bytes.
-/

namespace ProverAsm.Contract.Commit.Room

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

section
variable [Host]

/-- **`realloc` to `n` bytes from `rt` to `rt'`**, failing only if `Full` holds. -/
def ReallocTo (rt rt' : Runtime) (Full : Prop) (S n : Nat) : Prop :=
  ∀ σ n0, Spec (Kraken.label! "realloc")
    (fun m ↦ RtPre rt S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ Mapped m.dmem (reg m .rdi) n0 ∧
      NoWrap (reg m .rdi) n0 ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
      (reg m .rsi).toNat = n ∧ CallRule m)
    fun m m' ↦ let p := reg m .rdi; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ Full ∧ RtPost rt' S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ Host.refuses) ∨
        (q ≠ 0 ∧ RtPostRel rt' S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false

/-- `realloc`'s end, where a null answer has its reason `G` in the state at the call's return. -/
def ReallocEnd (rt : Runtime) (G : MachineState → Prop) (S n : Nat) (σ : RtState) (n0 : Nat) (m m' : MachineData) : Prop :=
  (∃ σ', ((reg m' .rax = 0 ∧ G ⟨m', retOf m⟩ ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ Host.refuses) ∨
    (reg m' .rax ≠ 0 ∧ RtPostRel rt S σ σ' (InRange (reg m .rdi) n0) (InRange (reg m .rdi) n0) m m' ∧
      Handed S σ σ' (InRange (reg m .rdi) n0) m m' (reg m' .rax) n ∧ MallocAligned n (reg m' .rax) ∧
      BytesAt m'.dmem (reg m' .rax) (bytesOf m.dmem (reg m .rdi) (min n0 n)) ∧
      σ'.live = (reg m' .rax, n) :: σ.live.erase (reg m .rdi, n0))) ∧ HoleKept m m') ∧ m'.df = false

/-- **`realloc` to `n` bytes from `rt` to `rt'`, its failure told of by the return state** (as `MallocVia`). -/
def ReallocVia (rt rt' : Runtime) (G Stp : MachineState → Prop) (S n : Nat) : Prop :=
  ∀ σ n0, SpecVia Stp (Kraken.label! "realloc")
    (fun m ↦ RtPre rt S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ Mapped m.dmem (reg m .rdi) n0 ∧
      NoWrap (reg m .rdi) n0 ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
      (reg m .rsi).toNat = n ∧ CallRule m) (ReallocEnd rt' G S n σ n0)

/-- **`posix_memalign` of `n` bytes at `align` from `rt` to `rt'`**: it reports a failure, or stores a null pointer,
only if `Full` holds. -/
def PosixMemalignTo (rt rt' : Runtime) (Full : Prop) (S align n : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "posix_memalign")
    (fun m ↦ PosixMemalignPre rt S σ m ∧ (reg m .rsi).toNat = align ∧ (reg m .rdx).toNat = n ∧ CallRule m)
    fun m m' ↦ (PosixMemalignPost rt' S σ m m' Host.refuses ∧
      ((reg m' .rax).setWidth 32 ≠ 0 ∨ WordAt m'.dmem (reg m .rdi) 8 0 → Full)) ∧ m'.df = false

/-- **`posix_memalign` of `n` bytes at `align` from `rt` to `rt'`, its failure told of by the return state** (as `MallocVia`). With the code `0` the
stored pointer is not null: it is the base of a live block. -/
def PosixMemalignVia (rt rt' : Runtime) (G Stp : MachineState → Prop) (S align n : Nat) : Prop :=
  ∀ σ, SpecVia Stp (Kraken.label! "posix_memalign")
    (fun m ↦ PosixMemalignPre rt S σ m ∧ (reg m .rsi).toNat = align ∧ (reg m .rdx).toNat = n ∧ CallRule m)
    fun m m' ↦ (PosixMemalignPost rt' S σ m m' Host.refuses ∧ ((reg m' .rax).setWidth 32 ≠ 0 → G ⟨m', retOf m⟩)) ∧ m'.df = false

/-- **`malloc` and `posix_memalign` at one runtime**, for every size: `G l` tells of a failure of the function `l` at its return. -/
structure AllocsVia (rt : Runtime) (G : Kraken.Label → MachineState → Prop) (Stp : MachineState → Prop) (S : Nat) : Prop where
  malloc : ∀ n, 0 < n → MallocVia rt rt (G "malloc") Stp S n
  memalign : ∀ align n, PosixMemalignVia rt rt (G "posix_memalign") Stp S align n

/-- **`Rooms` with `realloc` and `free`.** -/
structure RoomsR (R : Nat → Runtime) (Full : Prop) (S : Nat) : Prop extends Rooms R Full S where
  realloc : ∀ n a, 0 < n → ReallocTo (R (blockRoom n + a)) (R a) Full S n
  free : ∀ a, FreeSpec (R a) S

/-- The room that an aligned allocation of `n` bytes takes: the block, its header, and the padding of an alignment of at
most a page. -/
def alignedRoom (n : Nat) : Nat := n + 4224

/-- **`RoomsR` with `posix_memalign`**: `n` bytes, aligned to `8` or more and at most a page, take `alignedRoom n` of
the room. -/
structure RoomsM (R : Nat → Runtime) (Full : Prop) (S : Nat) : Prop extends RoomsR R Full S where
  memalign : ∀ k n a, 3 ≤ k → k ≤ 12 → 0 < n → PosixMemalignTo (R (alignedRoom n + a)) (R a) Full S (2 ^ k) n

end

end

public section

section
variable [Host] {rt rt' : Runtime} {Full : Prop} {S : Nat} {H : HoldSet}

theorem reallocTo_of (h : ReallocSpec rt S) {n : Nat} (hn : 0 < n) : ReallocTo rt rt True S n :=
  fun σ n0 m ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ by
    subst h6
    refine (h σ n0 m ⟨h1, h2, h3, h4, h5, hn, h7⟩).mono fun _ ⟨p1, p2, ⟨σ', hal, hk⟩, p3⟩ ↦ ⟨p1, p2, ⟨σ', ?_, hk⟩, p3⟩
    exact hal.imp_left fun ⟨e, hp, hl⟩ ↦ ⟨e, trivial, hp, hl⟩

theorem ReallocTo.via {Stp : MachineState → Prop} {n : Nat} (h : ReallocTo rt rt' Full S n) :
    ReallocVia rt rt' (fun _ ↦ Full) Stp S n := fun σ n0 m hm ↦ (h σ n0 m hm).mono fun _ ↦ .inl

theorem posixMemalignTo_of (h : PosixMemalignSpec rt S) (align n : Nat) :
    PosixMemalignTo rt rt True S align n := fun σ m ⟨h1, _, _, h2⟩ ↦
  (h σ m ⟨h1, h2⟩).mono fun _ ⟨p1, p2, p3, p4⟩ ↦ ⟨p1, p2, ⟨p3, fun _ ↦ trivial⟩, p4⟩

theorem PosixMemalignTo.via {Stp : MachineState → Prop} {align n : Nat} (h : PosixMemalignTo rt rt' Full S align n) :
    PosixMemalignVia rt rt' (fun _ ↦ Full) Stp S align n := fun σ m hm ↦
  (h σ m hm).mono fun _ ⟨p1, p2, ⟨p3, p4⟩, p5⟩ ↦ .inl ⟨p1, p2, ⟨p3, fun h ↦ p4 (.inl h)⟩, p5⟩

theorem AllocsVia.mono {G : Kraken.Label → MachineState → Prop} {Stp Stp' : MachineState → Prop} (h : AllocsVia rt G Stp S)
    (hs : ∀ st, Stp st → Stp' st) : AllocsVia rt G Stp' S :=
  ⟨fun n hn σ m hm ↦ (h.malloc n hn σ m hm).mono fun _ ↦ Or.imp_right (hs _),
    fun align n σ m hm ↦ (h.memalign align n σ m hm).mono fun _ ↦ Or.imp_right (hs _)⟩

/-- The C library's contracts, which tell nothing of a failure. -/
theorem AllocsVia.any {Stp : MachineState → Prop} (hm : MallocSpec rt S) (hp : PosixMemalignSpec rt S) :
    AllocsVia rt (fun _ _ ↦ True) Stp S :=
  ⟨fun _ hn ↦ (mallocTo_of hm hn).via, fun align n ↦ (posixMemalignTo_of hp align n).via⟩

/-- **Each runtime with the C library's contracts**, whose allocations can always fail. -/
theorem RoomsR.const (hm : MallocSpec rt S) (hc : CallocSpec rt S) (hr : ReallocSpec rt S) (hf : FreeSpec rt S) :
    RoomsR (fun _ ↦ rt) True S :=
  { Rooms.const hm hc with realloc := fun _ _ hn ↦ reallocTo_of hr hn, free := fun _ ↦ hf }

theorem ReallocTo.up {n S' : Nat} (h : ReallocTo rt rt' Full S n) (hle : S ≤ S') : ReallocTo rt rt' Full S' n :=
  fun σ n0 ↦ Spec.weaken (h σ n0)
    (fun _ ⟨a, l, mp, nw, ns, ps, d⟩ ↦
      ⟨RtPre.down hle a, l, mp, nw, fun i hi hs ↦ ns i hi (scratch_mono a.1 hle hs), ps, d⟩)
    fun _ _ hm ⟨⟨σ', hc, hk⟩, d⟩ ↦
      ⟨⟨σ', hc.imp (fun ⟨a, f, b, c⟩ ↦ ⟨a, f, RtPost.up hm.1.1 hle b, c⟩)
        fun ⟨a, b, c, e, f, g⟩ ↦ ⟨a, RtPostRel.up hm.1.1 hle b,
          Handed.up hm.1 (fun q hq ↦ by
            obtain ⟨i, hi, rfl⟩ := InRange.offset hq
            exact hm.2.2.2.2.1 i hi) c, e, f, g⟩, hk⟩, d⟩

theorem PosixMemalignTo.up {align n S' : Nat} (h : PosixMemalignTo rt rt' Full S align n) (hle : S ≤ S') :
    PosixMemalignTo rt rt' Full S' align n := fun σ ↦
  Spec.weaken (h σ)
    (fun _ ⟨⟨a, k, mp, nw, ns, ga, ps⟩, d⟩ ↦
      ⟨⟨RtPre.down hle a, k, mp, nw,
        fun i hi ↦ ⟨(ns i hi).1, fun hs ↦ (ns i hi).2 (scratch_mono a.1 hle hs)⟩, ga, ps⟩, d⟩)
    fun _ _ hm ⟨⟨⟨σ', hc, hk⟩, hf⟩, d⟩ ↦
      ⟨⟨⟨σ', hc.imp (fun ⟨e, q, a, b, c, hh, f, g⟩ ↦
          ⟨e, q, RtPost.up hm.1.1.1 hle a, b, c, Handed.up hm.1.1 (fun _ h ↦ h.elim) hh, f, g⟩)
        fun ⟨e, a, b⟩ ↦ ⟨e, RtPost.up hm.1.1.1 hle a, b⟩, hk⟩, hf⟩, d⟩

omit [Host] in
theorem Weaker.trans {rt'' : Runtime} (h : Weaker rt rt') (h' : Weaker rt' rt'') : Weaker rt rt'' :=
  fun σ d hi ↦ h' σ d (h σ d hi)

omit [Host] in
theorem Weaker.hold (h : Weaker rt rt') : Weaker (rt.hold H) (rt'.hold H) :=
  fun _ _ ⟨r, e, hi, hH⟩ ↦ ⟨r, e, h _ _ hi, hH⟩

theorem ReallocTo.hold {n : Nat} (h : ReallocTo rt rt' Full S n) : ReallocTo (rt.hold H) (rt'.hold H) Full S n :=
  fun σ n0 m ⟨hp, hb, h1, h2, h3, h4, h5⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    obtain ⟨hb, hL⟩ := mem_hold.mp hb
    have hG : ∀ q, H.F q → ¬ InRange (reg m .rdi) n0 q := fun _ hq ↦ hF.not_live hb hL hq
    refine (h r n0 m ⟨hr, hb, h1, h2, h3, h4, h5⟩).mono fun _ ⟨a, b, ⟨σ', hA, hh⟩, c⟩ ↦
      ⟨a, b, ⟨σ'.hold H, ?_, hh⟩, c⟩
    rcases hA with ⟨e, hf, hA, hl⟩ | ⟨e, hA, hH, e1, e2, hl⟩
    · exact .inl ⟨e, hf, RtPostRel.hold hA hF (fun _ _ h ↦ h) (hF.end_same hh hl.1), hold_live_eq hl.1, hl.2⟩
    · have ho := hH.off hF hG hh
      have hq := hF.toHeld.not_hidden (b := (_, _)) ho
      refine .inr ⟨e, RtPostRel.hold hA hF hG
        ⟨fun q hq hx ↦ hh q hx (hF.isNone hq hx), fun b hb ↦ ?_, fun b hb hbL ↦ ?_⟩,
        hH.hold hF hG hh, e1, e2, ?_⟩
      · rw [hl]
        exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne (by rintro rfl; exact hL hb)).mpr (hF.hid b hb).1)
      · rcases List.mem_cons.mp (hl ▸ hb) with rfl | hb
        · exact ho
        · exact hF.vis b (List.mem_of_mem_erase hb) hbL
      · exact hold_live_replace hl hq hL

theorem MallocTo.hold {n : Nat} (h : MallocTo rt rt' Full S n) : MallocTo (rt.hold H) (rt'.hold H) Full S n :=
  fun σ m ⟨hp, h1, h2⟩ ↦ by
    obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
    exact (h r m ⟨hr, h1, h2⟩).mono fun _ ⟨a, b, ⟨⟨σ', hA⟩, hz⟩, c⟩ ↦ ⟨a, b, ⟨⟨σ'.hold H, hA.hold hF⟩, hz⟩, c⟩

end

#guard_axioms RoomsR.const
#guard_axioms ReallocTo.hold

end

end ProverAsm.Contract.Commit.Room
