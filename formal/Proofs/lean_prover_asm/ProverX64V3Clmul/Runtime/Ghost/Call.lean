module

public import ProverX64V3Clmul.Runtime.Ghost.Rt
public import ProverX64V3Clmul.Runtime.Ghost.Bound
public import ProverX64V3Clmul.Runtime.Ghost.Step
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The allocator's calls of a ghost run (x86-64)

`Sim g st bs`: the state `g` of a claim's ghost run, and the state `st` of the machine at the same point, where the claim holds the blocks
`bs`. The registers, the flags and the program counter are the same; the memories agree on the claim's own bytes (`AllocRd`); the ghost
memory is the ghost runtime's (`GInv`) at a state whose blocks are `bs`.

`GAlloc g mid`: at `g` the ghost run calls `malloc`, `calloc`, `realloc`, `posix_memalign` or `free` under its contract at the ghost runtime, each return that
the contract allows being in `mid`. `GAlloc.lift`: then the claim is at that call in the machine (`AllocCall`), and each return of the real call
is the `Sim` of a return in `mid`.

**The ghost follows the real return** (`ghost_ret`). The real call goes through its contract on the real memory, which tells the claim what
`CallBack` and `NewBlock` say. The ghost memory after the call is built from that: the claim's own bytes and the new block as they are in the
real memory, whatever the block holds and wherever it lies, an address freed before included; the bytes of a block that the call took stay data memory,
and are the ghost runtime's then. The ghost runtime's contract
allows each such return, since it owned every byte off the claim's. That the new block is off the claim's bytes, off the hole and off the GOT slots, below
`2 ^ 63` bytes and aligned are facts of the real call (`NewBlock`, `MallocAligned`). Other claims' blocks do not occur: the claim cannot tell them
from the runtime's memory.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **A state of the ghost run and the machine's** (see the module's docstring). -/
structure Sim [Host] (S : Nat) (tb : BitVec 64) (R W X : BitVec 64 → Prop) (m : MachineData) (g st : MachineState)
    (bs : List (BitVec 64 × Nat)) : Prop where
  data : st.data = { g.data with dmem := st.data.dmem }
  pc : st.pc = g.pc
  rd : ∀ q, AllocRd S R W m bs q → st.data.dmem.get? q = g.data.dmem.get? q
  base : ∀ q, GBase S R W X m q → (g.data.dmem.get? q).isSome
  own : ∃ σ, GInv S tb R W X m σ g.data.dmem ∧ LiveApart σ g.data.dmem ∧ σ.live.Perm bs

/-- **`posix_memalign` has returned**, as its caller needs it (`PosixMemalignPost`, which also says that a failed call leaves the word at `out`): the
word is written in both cases, and nothing is given to the runtime. -/
def PosixMemalignBack [Host] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let a := (reg m .rsi).toNat; let n := (reg m .rdx).toNat
  ∃ σ', RtPost rt S σ σ' (InRange out 8) m m' ∧ NoGift σ σ' m ∧
    (((reg m' .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64, WordAt m'.dmem out 8 q.toNat ∧ Handed S σ σ' (fun _ ↦ False) m m' q n ∧
        q ≠ 0 ∧ q.toNat % a = 0 ∧ σ'.live = (q, n) :: σ.live) ∨
      ((reg m' .rax).setWidth 32 ≠ 0 ∧ σ'.live = σ.live ∧ Host.refuses)) ∧ HoleKept m m'

/-- **The ghost run is at a call of the allocator**, with `S'` bytes of the claim's stack for it. The call takes no block of `H`. -/
inductive GAlloc [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W X : BitVec 64 → Prop) (H : List (BitVec 64 × Nat)) (m : MachineData)
    (g : MachineState) (mid : MachineState → Prop) : Prop where
  | malloc {S' : Nat} {σ : RtState} (budget : rt.budget ≤ S') (sub : ∀ q, scratchRet g.data S' q → scratchRet m S q)
      (pc : g.pc = Kraken.label! "malloc")
      (pre : RtPre (ghostRt rt S tb R W X m) S' σ g.data ∧ 0 < (reg g.data .rdi).toNat ∧ CallRule g.data)
      (back : ∀ st', RetOf (fun m₁ m' ↦ (∃ σ', Allocated (ghostRt rt S tb R W X m) S' σ σ' m₁ m' (reg m' .rax) (reg m₁ .rdi).toNat
        (MallocAligned (reg m₁ .rdi).toNat) Host.refuses) ∧ m'.df = false) g.data st' → mid st')
  | calloc {S' : Nat} {σ : RtState} (budget : rt.budget ≤ S') (sub : ∀ q, scratchRet g.data S' q → scratchRet m S q)
      (pc : g.pc = Kraken.label! "calloc")
      (pre : RtPre (ghostRt rt S tb R W X m) S' σ g.data ∧ 0 < (reg g.data .rdi).toNat * (reg g.data .rsi).toNat ∧ CallRule g.data)
      (back : ∀ st', RetOf (fun m₁ m' ↦ CallocPost (ghostRt rt S tb R W X m) S' σ m₁ m' Host.refuses ∧ m'.df = false) g.data st' → mid st')
  | realloc {S' : Nat} {σ : RtState} {n0 : Nat} (budget : rt.budget ≤ S') (sub : ∀ q, scratchRet g.data S' q → scratchRet m S q)
      (pc : g.pc = Kraken.label! "realloc")
      (pre : RtPre (ghostRt rt S tb R W X m) S' σ g.data ∧ (reg g.data .rdi, n0) ∈ σ.live ∧ 0 < (reg g.data .rsi).toNat ∧ CallRule g.data) (own : (reg g.data .rdi, n0) ∉ H)
      (back : ∀ st', RetOf (fun m₁ m' ↦ let p := reg m₁ .rdi; let n := (reg m₁ .rsi).toNat; let q := reg m' .rax
        (∃ σ', ((q = 0 ∧ RtPost (ghostRt rt S tb R W X m) S' σ σ' (fun _ ↦ False) m₁ m' ∧ σ'.live = σ.live ∧ Host.refuses) ∨
          (q ≠ 0 ∧ RtPostRel (ghostRt rt S tb R W X m) S' σ σ' (InRange p n0) (InRange p n0) m₁ m' ∧
            Handed S' σ σ' (InRange p n0) m₁ m' q n ∧ MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m₁.dmem p (min n0 n)) ∧
            σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m₁ m') ∧ m'.df = false) g.data st' → mid st')
  | memalign {S' : Nat} {σ : RtState} (budget : rt.budget ≤ S') (sub : ∀ q, scratchRet g.data S' q → scratchRet m S q)
      (pc : g.pc = Kraken.label! "posix_memalign")
      (pre : PosixMemalignPre (ghostRt rt S tb R W X m) S' σ g.data ∧ CallRule g.data) (out : ∀ q, InRange (reg g.data .rdi) 8 q → scratchRet m S q)
      (back : ∀ st', RetOf (fun m₁ m' ↦ PosixMemalignBack (ghostRt rt S tb R W X m) S' σ m₁ m' ∧ m'.df = false) g.data st' → mid st')
  | free {S' : Nat} {σ : RtState} {n : Nat} (budget : rt.budget ≤ S') (sub : ∀ q, scratchRet g.data S' q → scratchRet m S q)
      (pc : g.pc = Kraken.label! "free")
      (pre : RtPre (ghostRt rt S tb R W X m) S' σ g.data ∧ (reg g.data .rdi, n) ∈ σ.live ∧ CallRule g.data) (own : (reg g.data .rdi, n) ∉ H)
      (back : ∀ st', RetOf (fun m₁ m' ↦ FreePost (ghostRt rt S tb R W X m) S' σ n m₁ m' ∧ m'.df = false) g.data st' → mid st')

end

public section

private theorem range_at (a : BitVec 64) {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by generalize BitVec.ofNat 64 i = x; bv_omega, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem range_idx {a : BitVec 64} {n : Nat} {q : BitVec 64} (h : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

private theorem wordAt_of {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hs : ∀ q, InRange a n q → d'.get? q = d.get? q) : WordAt d' a n v := by
  refine ⟨fun i hi ↦ by rw [hs _ (range_at a hi)]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  exact congrArg List.sum (List.map_congr_left fun i hi ↦ by rw [hs _ (range_at a (List.mem_range.mp hi))])

/-- Two ranges with no common byte are apart. -/
theorem apart_of {a b : BitVec 64} {n k : Nat} (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + k ≤ 2 ^ 64) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ q, InRange a n q → ¬ InRange b k q) : Apart a n b k := by
  unfold Apart
  by_cases hle : a.toNat ≤ b.toNat
  · by_cases hx : a.toNat + n ≤ b.toNat
    · exact .inl hx
    · exact absurd ((inRange_nat hb).mpr ⟨Nat.le_refl _, by omega⟩) (h b ((inRange_nat ha).mpr ⟨hle, by omega⟩))
  · by_cases hx : b.toNat + k ≤ a.toNat
    · exact .inr hx
    · exact absurd ((inRange_nat hb).mpr ⟨by omega, by omega⟩) (h a ((inRange_nat ha).mpr ⟨Nat.le_refl _, by omega⟩))

section
variable [Host] {rt : Runtime} {S S' : Nat} {tb : BitVec 64} {R W X : BitVec 64 → Prop} {m : MachineData}

theorem GBase.of_rd {q : BitVec 64} (h : AllocRd S R W m [] q) : GBase S R W X m q := .inl h

private theorem got_base {l : Label} (hl : l ∈ runtimeSyms) {q : BitVec 64} (h : InRange (gotAddr l) 8 q) : GBase S R W X m q :=
  .inr (.inl ⟨l, hl, h⟩)

/-- A byte that the claim has or that is in a block, in the ghost memory's terms. -/
private theorem not_own {σ : RtState} {d : DataMem} (h : GInv S tb R W X m σ d) {bs : List (BitVec 64 × Nat)} (hp : σ.live.Perm bs)
    {q : BitVec 64} (hq : AllocRd S R W m bs q) : ¬ σ.own q := fun ho ↦ by
  obtain ⟨h1, h2⟩ := (h.own q).mp ho
  rcases allocRd_iff.mp hq with hq | hq
  · exact h1 (.inl hq)
  · exact h2 (hq.perm hp.symm)

/-- **The ghost's return**, built from the real one (see the module's docstring). `bs₀` are the blocks that the call leaves the claim of `bs`, and `G` the
bytes of the block that it takes, `O` those that it writes for the claim; `L'` are the live blocks then, `bs'` in another order. -/
private theorem ghost_ret_out {gd : MachineData} {gpc : Int64} {d : DataMem} {st' : MachineState} {bs bs₀ bs' L' : List (BitVec 64 × Nat)} {σ : RtState}
    {G O : BitVec 64 → Prop} (hs : Sim S tb R W X m ⟨gd, gpc⟩ ⟨{ gd with dmem := d }, gpc⟩ bs)
    (hsub : ∀ q, scratchRet gd S' q → scratchRet m S q)
    (hpre : RtPre (ghostRt rt S tb R W X m) S' σ gd) (hp : σ.live.Perm bs)
    (hc : CallBack S S' R W m bs₀ O ⟨{ gd with dmem := d }, gpc⟩ st')
    (h₀ : ∀ b ∈ bs₀, b ∈ bs) (hG : ∀ q, InWords bs q → InWords bs₀ q ∨ G q) (hG' : ∀ q, G q → InWords bs q ∧ ¬ InWords bs₀ q) (hL : L'.Perm bs')
    (hnew : ∀ b ∈ bs', b ∈ bs₀ ∨ NewBlock S R W m bs₀ st'.data.dmem b.1 b.2) (hdis : L'.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hold : ∀ b ∈ bs₀, b ∈ bs') (hx : ∀ b ∈ bs', ∀ q, InRange b.1 b.2 q → ¬ X q)
    (hO : ∀ q, AnyGot q → ¬ O q) :
    ∃ g', ∃ σ' : RtState, RetOf (fun _ _ ↦ True) gd ⟨{ st'.data with dmem := g' }, st'.pc⟩ ∧
      Sim S tb R W X m ⟨{ st'.data with dmem := g' }, st'.pc⟩ st' bs' ∧ σ'.live = L' ∧
      RtPostRel (ghostRt rt S tb R W X m) S' σ σ' (fun q ↦ G q ∨ O q) G gd { st'.data with dmem := g' } ∧
      HoleKept gd { st'.data with dmem := g' } ∧ ∀ q, σ'.own q → σ.own q ∨ G q := by
  obtain ⟨hstk, hinv, hla, -, hgot, hgs⟩ := hpre
  have hi : GInv S tb R W X m σ gd.dmem := hinv
  have words₀ : ∀ q, InWords bs₀ q → InWords bs q := fun q hq ↦ hq.imp fun b hb ↦ ⟨h₀ b hb.1, hb.2⟩
  have words' : ∀ q, InWords bs₀ q → InWords bs' q := fun q hq ↦ hq.imp fun b hb ↦ ⟨hold b hb.1, hb.2⟩
  -- the claim's bytes and the blocks are off the hole
  have hole_base : ∀ q, GBase S R W X m q → ¬ InHole q := fun q hq hh ↦ ((hi.own q).mp (hi.hole q hh)).1 hq
  have hole_words : ∀ q, InWords bs' q → ¬ InHole q := by
    rintro q ⟨b, hb, hq⟩ hh
    rcases hnew b hb with hb | hb
    · exact ((hi.own q).mp (hi.hole q hh)).2 ⟨b, hp.mem_iff.mpr (h₀ b hb), hq⟩
    · exact hb.hole q hq hh
  have base_words : ∀ q, GBase S R W X m q → ¬ InWords bs' q := by
    rintro q hq ⟨b, hb, hr⟩
    rcases hnew b hb with hb' | hb'
    · exact hi.base q hq ⟨b, hp.mem_iff.mpr (h₀ b hb'), hr⟩
    · rcases hq with hq | ⟨l, hl, hq⟩ | hq
      · exact hb'.off q hr (allocRd_iff.mpr (.inl hq))
      · obtain ⟨i, hi, rfl⟩ := range_idx hq
        exact hb'.got l hl i hi hr
      · exact hx b hb q hr hq
  classical
  obtain ⟨g', hg'⟩ := exists_mem fun q ↦ if InHole q then some (markByte L' q) else if AllocRd S R W m bs' q then st'.data.dmem.get? q else
    if AnyGot q ∨ X q then gd.dmem.get? q else some ((gd.dmem.get? q).getD 0)
  have rd_hole : ∀ q, AllocRd S R W m bs' q → ¬ InHole q := fun q hq ↦
    (allocRd_iff.mp hq).elim (fun h ↦ hole_base q (.inl h)) (hole_words q)
  have g_rd : ∀ q, AllocRd S R W m bs' q → g'.get? q = st'.data.dmem.get? q := fun q hq ↦ by
    rw [hg', ite_eq_right (rd_hole q hq), ite_eq_left hq]
  have g_got : ∀ q, AnyGot q ∨ X q → ¬ AllocRd S R W m bs' q → g'.get? q = gd.dmem.get? q := fun q hq hn ↦ by
    rw [hg', ite_eq_right (hole_base q (.inr hq)), ite_eq_right hn, ite_eq_left hq]
  -- a byte that the ghost runtime does not own and that the call does not take: the claim's still
  have cases : ∀ q, ¬ σ.own q → ¬ G q → AllocRd S R W m bs₀ q ∨ (AnyGot q ∨ X q) ∧ ¬ AllocRd S R W m bs' q := by
    intro q ho hg
    by_cases hb : GBase S R W X m q
    · rcases hb with hb | hb
      · exact .inl (allocRd_iff.mpr (.inl hb))
      · by_cases hr : AllocRd S R W m bs' q
        · rcases allocRd_iff.mp hr with hr | hr
          · exact .inl (allocRd_iff.mpr (.inl hr))
          · exact absurd hr (base_words q (.inr hb))
        · exact .inr ⟨hb, hr⟩
    · have hw : InWords σ.live q := Classical.byContradiction fun hw ↦ ho ((hi.own q).mpr ⟨hb, hw⟩)
      exact .inl (allocRd_iff.mpr (.inr ((hG q (hw.perm hp)).resolve_right hg)))
  have rd₀ : ∀ q, AllocRd S R W m bs₀ q → AllocRd S R W m bs q ∧ AllocRd S R W m bs' q := fun q hq ↦
    (allocRd_iff.mp hq).elim (fun h ↦ ⟨allocRd_iff.mpr (.inl h), allocRd_iff.mpr (.inl h)⟩) fun h ↦
      ⟨allocRd_iff.mpr (.inr (words₀ q h)), allocRd_iff.mpr (.inr (words' q h))⟩
  have hsame : ∀ q, ¬ (σ.own q ∨ scratch gd S' q ∨ (G q ∨ O q) ∨ (gd.dmem.get? q).isNone) → g'.get? q = gd.dmem.get? q := by
    intro q hq
    rcases cases q (fun h ↦ hq (.inl h)) (fun h ↦ hq (.inr (.inr (.inl (.inl h))))) with h | ⟨h1, h2⟩
    · rw [g_rd q (rd₀ q h).2, hc.mem q h (fun hsc ↦ hq (.inr (.inl hsc))) fun ho ↦ hq (.inr (.inr (.inl (.inr ho))))]
      exact hs.rd q (rd₀ q h).1
    · exact g_got q h1 h2
  have hkept : ∀ q, ¬ (σ.own q ∨ G q) → (gd.dmem.get? q).isSome → (g'.get? q).isSome := by
    intro q hq hm
    rcases cases q (fun h ↦ hq (.inl h)) (fun h ↦ hq (.inr h)) with h | ⟨h1, h2⟩
    · rw [g_rd q (rd₀ q h).2]
      refine hc.mapped q h ?_
      rw [hs.rd q (rd₀ q h).1]
      exact hm
    · rwa [g_got q h1 h2]
  have hlive : ∀ b ∈ L', b ∈ bs₀ ∨ NewBlock S R W m bs₀ st'.data.dmem b.1 b.2 := fun b hb ↦ hnew b (hL.mem_iff.mp hb)
  have hinv' : GInv S tb R W X m { σ with own := fun q ↦ ¬ GBase S R W X m q ∧ ¬ InWords L' q, live := L' } g' := by
    refine ⟨fun q ↦ Iff.rfl, fun q hq ↦ ⟨fun h ↦ hole_base q h hq, fun h ↦ hole_words q (h.perm hL) hq⟩,
      fun q hq h ↦ base_words q hq (h.perm hL), fun q hq ↦ by rw [hg', ite_eq_left hq], fun q ho ↦ ?_, hi.tls, hi.thr⟩
    by_cases hh : InHole q
    · rw [hg', ite_eq_left hh]
      rfl
    have hr : ¬ AllocRd S R W m bs' q := fun h ↦ (allocRd_iff.mp h).elim (fun h ↦ ho.1 (.inl h)) fun h ↦ ho.2 (h.perm hL.symm)
    rw [hg', ite_eq_right hh, ite_eq_right hr, ite_eq_right fun h ↦ ho.1 (.inr h)]
    rfl
  have hla' : LiveApart { σ with own := fun q ↦ ¬ GBase S R W X m q ∧ ¬ InWords L' q, live := L' } g' := by
    refine ⟨fun b hb i hi ho ↦ ho.2 ⟨b, hb, range_at _ hi⟩, hdis, fun b hb ↦ ?_⟩
    have hin : ∀ i < b.2, AllocRd S R W m bs' (b.1 + BitVec.ofNat 64 i) := fun i hi ↦
      allocRd_iff.mpr (.inr ⟨b, hL.mem_iff.mp hb, range_at _ hi⟩)
    rcases hlive b hb with hb' | hb'
    · obtain ⟨h1, h2⟩ := hla.2.2 b (hp.mem_iff.mpr (h₀ b hb'))
      refine ⟨fun i hi ↦ hkept _ (not_or.mpr ⟨hla.1 b (hp.mem_iff.mpr (h₀ b hb')) i hi, fun hg ↦ (hG' _ hg).2 ⟨b, hb', range_at _ hi⟩⟩) (h1 i hi), h2⟩
    · refine ⟨fun i hi ↦ ?_, hb'.noWrap, hb'.ne, hb'.size, hb'.pos, hb'.top⟩
      rw [g_rd _ (hin i hi)]
      exact hb'.mapped i hi
  have hstk' : ∀ q, scratchRet gd S' q → AllocRd S R W m bs q := fun q hq ↦ .inr (.inr (.inl (hsub q hq)))
  have hret : retOf { gd with dmem := d } = retOf gd := by
    unfold retOf
    refine congrArg (fun x ↦ Int64.ofBitVec (BitVec.ofInt 64 (x.getD 0))) (loadInt_on fun i hi ↦ hs.rd _ (hstk' _ ?_))
    rw [show rspOf { gd with dmem := d } = rspOf gd from rfl]
    have h1 := hstk.1
    have h2 := hstk.2.1
    unfold scratchRet
    have hr : (rspOf gd - BitVec.ofNat 64 S').toNat = (rspOf gd).toNat - S' := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : S' < 2 ^ 64)]
      have := (rspOf gd).isLt
      omega
    refine (inRange_nat (by omega)).mpr ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega), hr]
    omega
  have howns : ∀ q, ¬ GBase S R W X m q ∧ ¬ InWords L' q → σ.own q ∨ G q := fun q ho ↦ by
    by_cases hw : InWords σ.live q
    · exact (hG q (hw.perm hp)).elim (fun h ↦ absurd ((words' q h).perm hL.symm) ho.2) .inr
    · exact .inl ((hi.own q).mpr ⟨ho.1, hw⟩)
  refine ⟨g', _, ⟨hc.pc.trans hret, hc.rsp, trivial⟩, ⟨rfl, rfl, fun q hq ↦ (g_rd q hq).symm, fun q hq ↦ ?_, _, hinv', hla', hL⟩, rfl,
    ⟨⟨hc.regs, hkept⟩, hinv', hla', hsame, fun q ho ↦ ?_, ⟨fun l hl ↦ ?_, fun b hb ↦ ?_, hgot.2.2⟩, rfl, rfl⟩, fun q hq hn ↦ ?_, howns⟩
  · refine hkept q (not_or.mpr ⟨fun ho ↦ ((hi.own q).mp ho).1 hq, fun hg ↦ ?_⟩) (hs.base q hq)
    exact hi.base q hq ((hG' q hg).1.perm hp.symm)
  · exact (howns q ho).imp_right fun h ↦ .inr (.inl h)
  · obtain ⟨hw, hnw, -⟩ := hgot.1 l hl
    refine ⟨wordAt_of hw fun q hq ↦ hsame q ?_, hnw, fun i hi' ho ↦ ho.1 (got_base hl (range_at _ hi'))⟩
    have hb : GBase S R W X m q := got_base hl hq
    rintro (h | h | (h | h) | h)
    · exact ((hi.own q).mp h).1 hb
    · obtain ⟨i, hi', rfl⟩ := range_idx hq
      exact hgs l hl i hi' (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · exact hi.base q hb ((hG' q h).1.perm hp.symm)
    · exact hO q ⟨l, hl, hq⟩ h
    · have := hs.base q hb
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact nomatch this
  · rcases hlive b hb with hb' | hb'
    · exact hgot.2.1 b (hp.mem_iff.mpr (h₀ b hb'))
    · exact hb'.got
  · rw [hi.marks q hq] at hn
    exact nomatch hn

/-- **The ghost's return** from a call that writes nothing for the claim. -/
theorem ghost_ret {gd : MachineData} {gpc : Int64} {d : DataMem} {st' : MachineState} {bs bs₀ bs' L' : List (BitVec 64 × Nat)} {σ : RtState}
    {G : BitVec 64 → Prop} (hs : Sim S tb R W X m ⟨gd, gpc⟩ ⟨{ gd with dmem := d }, gpc⟩ bs)
    (hsub : ∀ q, scratchRet gd S' q → scratchRet m S q)
    (hpre : RtPre (ghostRt rt S tb R W X m) S' σ gd) (hp : σ.live.Perm bs)
    (hc : CallBack S S' R W m bs₀ (fun _ ↦ False) ⟨{ gd with dmem := d }, gpc⟩ st')
    (h₀ : ∀ b ∈ bs₀, b ∈ bs) (hG : ∀ q, InWords bs q → InWords bs₀ q ∨ G q) (hG' : ∀ q, G q → InWords bs q ∧ ¬ InWords bs₀ q) (hL : L'.Perm bs')
    (hnew : ∀ b ∈ bs', b ∈ bs₀ ∨ NewBlock S R W m bs₀ st'.data.dmem b.1 b.2) (hdis : L'.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hold : ∀ b ∈ bs₀, b ∈ bs') (hx : ∀ b ∈ bs', ∀ q, InRange b.1 b.2 q → ¬ X q) :
    ∃ g', ∃ σ' : RtState, RetOf (fun _ _ ↦ True) gd ⟨{ st'.data with dmem := g' }, st'.pc⟩ ∧
      Sim S tb R W X m ⟨{ st'.data with dmem := g' }, st'.pc⟩ st' bs' ∧ σ'.live = L' ∧
      RtPostRel (ghostRt rt S tb R W X m) S' σ σ' G G gd { st'.data with dmem := g' } ∧ HoleKept gd { st'.data with dmem := g' } := by
  obtain ⟨g', σ', h1, h2, h3, h4, h5, -⟩ := ghost_ret_out hs hsub hpre hp hc h₀ hG hG' hL hnew hdis hold hx fun _ _ h ↦ h
  exact ⟨g', σ', h1, h2, h3, by simpa only [or_false] using h4, h5⟩

/-! ## The calls -/

omit [Host] in
private theorem not_both {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + k ≤ 2 ^ 64)
    (h1 : InRange a n q) (h2 : InRange b k q) : False := by
  rw [inRange_nat ha] at h1
  rw [inRange_nat hb] at h2
  unfold Apart at h
  omega

/-- A new block is apart from the blocks that the claim kept. -/
private theorem new_pairwise {bs₀ L₀ : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {n : Nat} (hb : NewBlock S R W m bs₀ d p n)
    (hL : ∀ b ∈ L₀, b ∈ bs₀) (hm : ∀ b ∈ L₀, 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64)
    (h : L₀.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) : ((p, n) :: L₀).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
  refine List.pairwise_cons.mpr ⟨fun b hb' ↦ ?_, h⟩
  have ht := hb.top
  show Apart p n b.1 b.2
  exact apart_of (by omega) (Nat.le_of_lt (hm b hb').2) hb.pos (hm b hb').1 fun q h1 h2 ↦
    hb.off q h1 (allocRd_iff.mpr (.inr ⟨b, hL b hb', h2⟩))

/-- The new block was the ghost runtime's, or is in the block that the call took. -/
private theorem handed_of {gd m' : MachineData} {d : DataMem} {bs bs₀ : List (BitVec 64 × Nat)} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {p : BitVec 64} {n : Nat} (hi : GInv S tb R W X m σ gd.dmem) (hp : σ.live.Perm bs)
    (hsub : ∀ q, scratchRet gd S' q → scratchRet m S q) (hG : ∀ q, InWords bs q → InWords bs₀ q ∨ G q)
    (hb : NewBlock S R W m bs₀ d p n) (hx : ∀ q, InRange p n q → ¬ X q) (hla : LiveApart σ' m'.dmem) (hm : (p, n) ∈ σ'.live) : Handed S' σ σ' G gd m' p n := by
  refine ⟨(hla.2.2 _ hm).1, hb.noWrap, fun i hi' ↦ ⟨?_, hla.1 _ hm i hi', fun h ↦ hb.off _ (range_at _ hi') (.inr (.inr (.inl (hsub _ h))))⟩⟩
  by_cases hw : InWords σ.live (p + BitVec.ofNat 64 i)
  · rcases hG _ (hw.perm hp) with h | h
    · exact absurd (allocRd_iff.mpr (.inr h)) (hb.off _ (range_at _ hi'))
    · exact .inr (.inr h)
  · refine .inl ((hi.own _).mpr ⟨?_, hw⟩)
    rintro (h | ⟨l, hl, h⟩ | h)
    · exact hb.off _ (range_at _ hi') (allocRd_iff.mpr (.inl h))
    · obtain ⟨j, hj, e⟩ := range_idx h
      exact hb.got l hl j hj (e ▸ range_at _ hi')
    · exact hx _ (range_at _ hi') h

omit [Host] in
/-- The blocks without one of them: its bytes are in no other, and the rest are apart and data memory. -/
private theorem erase_facts {σ : RtState} {d : DataMem} {bs : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (hla : LiveApart σ d)
    (hp : σ.live.Perm bs) (hb : b ∈ σ.live) :
    (∀ q, InWords bs q → InWords (bs.erase b) q ∨ InRange b.1 b.2 q) ∧
      (∀ q, InRange b.1 b.2 q → InWords bs q ∧ ¬ InWords (bs.erase b) q) ∧
      ((σ.live.erase b).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
      ∀ b' ∈ σ.live.erase b, 0 < b'.2 ∧ b'.1.toNat + b'.2 < 2 ^ 64 := by
  have hnd := hp.nodup_iff.mp (live_nodup hla)
  refine ⟨?_, fun q hq ↦ ⟨⟨b, hp.mem_iff.mp hb, hq⟩, ?_⟩, hla.2.1.sublist List.erase_sublist, fun b' hb' ↦
    (hla.2.2 b' (List.mem_of_mem_erase hb')).2.2.2.2⟩
  · rintro q ⟨b', hb', hq⟩
    by_cases he : b' = b
    · exact .inr (he ▸ hq)
    · exact .inl ⟨b', (List.mem_erase_of_ne he).mpr hb', hq⟩
  · rintro ⟨b', hb', hq'⟩
    obtain ⟨hne, hb'⟩ := (List.Nodup.mem_erase_iff hnd).mp hb'
    have h1 := hla.2.2 b hb
    have h2 := hla.2.2 b' (hp.mem_iff.mpr hb')
    exact not_both (live_apart hla.2.1 _ hb _ (hp.mem_iff.mpr hb') (Ne.symm hne)) (Nat.le_of_lt h1.2.2.2.2.2) (Nat.le_of_lt h2.2.2.2.2.2) hq hq'

/-- A call of the ghost runtime leaves the bytes that the claim has without its blocks, off its stack, and the shared blocks. -/
private theorem base_same_out {gd m' : MachineData} {σ σ' : RtState} {G G' : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)} (hi : GInv S tb R W X m σ gd.dmem)
    (hla : LiveApart σ gd.dmem) (hb : ∀ q, GBase S R W X m q → (gd.dmem.get? q).isSome) (hsub : ∀ q, scratchRet gd S' q → scratchRet m S q)
    (hG : ∀ q, G q → InWords σ.live q ∧ ¬ InWords H q ∨ scratchRet m S q) (hH : ∀ b ∈ H, b ∈ σ.live)
    (h : RtPostRel (ghostRt rt S tb R W X m) S' σ σ' G G' gd m') :
    ∀ q, GBase S R W X m q ∧ ¬ scratchRet m S q ∨ InWords H q → m'.dmem.get? q = gd.dmem.get? q := fun q hq ↦ h.2.2.2.1 q fun h' ↦ by
  have hsome : (gd.dmem.get? q).isSome := by
    rcases hq with hq | ⟨b, hb', hq⟩
    · exact hb q hq.1
    · obtain ⟨i, hi', rfl⟩ := range_idx hq
      exact (hla.2.2 b (hH b hb')).1 i hi'
  rcases h' with h' | h' | h' | h'
  · obtain ⟨h1, h2⟩ := (hi.own q).mp h'
    exact hq.elim (fun hq ↦ h1 hq.1) fun ⟨b, hb', hq⟩ ↦ h2 ⟨b, hH b hb', hq⟩
  · have hs := hsub q (Nat.lt_of_lt_of_le h' (Nat.le_add_right _ _))
    exact hq.elim (fun hq ↦ hq.2 hs) fun ⟨b, hb', hq⟩ ↦ hi.base q (.inl (.inr (.inr (.inl hs)))) ⟨b, hH b hb', hq⟩
  · rcases hG q h' with hg | hs
    · exact hq.elim (fun hq ↦ hi.base q hq.1 hg.1) hg.2
    · exact hq.elim (fun hq ↦ hq.2 hs) fun ⟨b, hb', hq⟩ ↦ hi.base q (.inl (.inr (.inr (.inl hs)))) ⟨b, hH b hb', hq⟩
  · rw [Option.isNone_iff_eq_none] at h'
    rw [h'] at hsome
    exact nomatch hsome

private theorem base_same {gd m' : MachineData} {σ σ' : RtState} {G : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)} (hi : GInv S tb R W X m σ gd.dmem)
    (hla : LiveApart σ gd.dmem) (hb : ∀ q, GBase S R W X m q → (gd.dmem.get? q).isSome) (hsub : ∀ q, scratchRet gd S' q → scratchRet m S q)
    (hG : ∀ q, G q → InWords σ.live q) (hH : ∀ b ∈ H, b ∈ σ.live) (hHG : ∀ q, InWords H q → ¬ G q)
    (h : RtPostRel (ghostRt rt S tb R W X m) S' σ σ' G G gd m') :
    ∀ q, GBase S R W X m q ∧ ¬ scratchRet m S q ∨ InWords H q → m'.dmem.get? q = gd.dmem.get? q :=
  base_same_out hi hla hb hsub (fun q h ↦ .inl ⟨hG q h, fun hq ↦ hHG q hq h⟩) hH h

/-- What a real call says of a claim that reads the shared blocks `H`, in the terms of a claim that has them. -/
private theorem back_shared {H bs : List (BitVec 64 × Nat)} {G : BitVec 64 → Prop} {st st' : MachineState}
    (h : CallBack S S' (fun q ↦ R q ∨ InWords H q) W m bs G st st') : CallBack S S' R W m (bs ++ H) G st st' :=
  ⟨h.pc, h.rsp, h.regs, h.df, fun q hq ↦ h.mem q (allocRd_shared.mpr hq), fun q hq ↦ h.mapped q (allocRd_shared.mpr hq)⟩

private theorem new_shared {H bs : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {n : Nat}
    (h : NewBlock S (fun q ↦ R q ∨ InWords H q) W m bs d p n) : NewBlock S R W m (bs ++ H) d p n :=
  { h with off := fun q hq h' ↦ h.off q hq (allocRd_shared.mpr h') }

/-- **A call of the allocator in the ghost run is one in the machine**, each of whose returns is the `Sim` of a return in the ghost run, the bytes
that the claim has without its blocks the same off its stack, and the shared blocks `H` the same: in the machine the claim holds the others only, and reads those of `H` as
bytes of its own. After the call the claim holds one of two lists of blocks, which the return's state fixes (`f`). -/
theorem GAlloc.lift {gd : MachineData} {gpc : Int64} {d : DataMem} {bs H : List (BitVec 64 × Nat)} {mid : MachineState → Prop}
    (hs : Sim S tb R W X m ⟨gd, gpc⟩ ⟨{ gd with dmem := d }, gpc⟩ (bs ++ H)) (h : GAlloc rt S tb R W X H m ⟨gd, gpc⟩ mid) :
    ∃ f : MachineState → Bool → List (BitVec 64 × Nat), AllocCall rt S tb (fun q ↦ R q ∨ InWords H q) W m bs ⟨{ gd with dmem := d }, gpc⟩ fun bs' st' ↦
      (∃ i, bs' = f st' i) ∧ ((∀ b ∈ bs', ∀ q, InRange b.1 b.2 q → ¬ X q) → ∃ g', Sim S tb R W X m g' st' (bs' ++ H) ∧ mid g' ∧
        ∀ q, GBase S R W X m q ∧ ¬ scratchRet m S q ∨ InWords H q → g'.data.dmem.get? q = gd.dmem.get? q) := by
  obtain ⟨σ₀, hi₀, hla₀, hp₀⟩ := hs.own
  have perm : ∀ {S' σ}, RtPre (ghostRt rt S tb R W X m) S' σ gd → σ.live.Perm (bs ++ H) := fun hpre ↦
    (GInv.live_perm (show GInv S tb R W X m _ gd.dmem from hpre.2.1) hi₀ hpre.2.2.1 hla₀).trans hp₀
  have shared : ∀ {S' σ}, RtPre (ghostRt rt S tb R W X m) S' σ gd → ∀ b ∈ H, b ∈ σ.live := fun hpre b hb ↦
    (perm hpre).mem_iff.mpr (List.mem_append_right _ hb)
  -- The shared blocks are off the bytes held off, and off a block that is not one of them.
  have hxs : ∀ bs', (∀ b ∈ bs', ∀ q, InRange b.1 b.2 q → ¬ X q) → ∀ b ∈ bs' ++ H, ∀ q, InRange b.1 b.2 q → ¬ X q := fun bs' hx b hb q hq hX ↦
    (List.mem_append.mp hb).elim (fun hb ↦ hx b hb q hq hX) fun hb ↦ hi₀.base q (.inr (.inr hX)) ⟨b, hp₀.mem_iff.mpr (List.mem_append_right _ hb), hq⟩
  have off : ∀ {S' σ} {b : BitVec 64 × Nat}, RtPre (ghostRt rt S tb R W X m) S' σ gd → b ∈ σ.live → b ∉ H → ∀ q, InWords H q → ¬ InRange b.1 b.2 q :=
    fun {S' σ b} hpre hb hn q ⟨b', hb', hq'⟩ hq ↦ by
      have hl := shared hpre b' hb'
      exact not_both (live_apart hpre.2.2.1.2.1 _ hb _ hl fun e ↦ hn (e ▸ hb')) (Nat.le_of_lt (hpre.2.2.1.2.2 b hb).2.2.2.2.2)
        (Nat.le_of_lt (hpre.2.2.1.2.2 b' hl).2.2.2.2.2) hq hq'
  have call : ∀ {S' σ}, rt.budget ≤ S' → (∀ q, scratchRet gd S' q → scratchRet m S q) → RtPre (ghostRt rt S tb R W X m) S' σ gd →
      CallRule gd → HeapCall rt S S' m ⟨{ gd with dmem := d }, gpc⟩ := fun hb hsub hpre hdf ↦
    ⟨hb, ⟨hpre.1.1, hpre.1.2.1, fun i hi ↦ by
      have h1 : d.get? (rspOf gd - BitVec.ofNat 64 _ + BitVec.ofNat 64 i) = gd.dmem.get? _ :=
        hs.rd _ (.inr (.inr (.inl (hsub _ (range_at _ hi)))))
      show (d.get? _).isSome = true
      exact h1.symm ▸ hpre.1.2.2 i hi⟩, hsub, hdf⟩
  have none : ∀ {S' σ st'}, (∀ q, scratchRet gd S' q → scratchRet m S q) → RtPre (ghostRt rt S tb R W X m) S' σ gd →
      CallBack S S' R W m (bs ++ H) (fun _ ↦ False) ⟨{ gd with dmem := d }, gpc⟩ st' → (∀ b ∈ bs ++ H, ∀ q, InRange b.1 b.2 q → ¬ X q) → _ := fun {S' σ st'} hsub hpre hc hx ↦
    ghost_ret (bs₀ := bs ++ H) (bs' := bs ++ H) (L' := σ.live) (G := fun _ ↦ False) hs hsub hpre (perm hpre) hc (fun _ h ↦ h)
      (fun _ h ↦ .inl h) (fun _ h ↦ h.elim) (perm hpre) (fun _ h ↦ .inl h) hpre.2.2.1.2.1 (fun _ h ↦ h) hx
  have new : ∀ {S' σ st' p n}, (∀ q, scratchRet gd S' q → scratchRet m S q) → RtPre (ghostRt rt S tb R W X m) S' σ gd →
      CallBack S S' R W m (bs ++ H) (fun _ ↦ False) ⟨{ gd with dmem := d }, gpc⟩ st' → NewBlock S R W m (bs ++ H) st'.data.dmem p n →
      (∀ b ∈ (p, n) :: (bs ++ H), ∀ q, InRange b.1 b.2 q → ¬ X q) → _ := fun {S' σ st' p n} hsub hpre hc hb hx ↦
    ghost_ret (bs₀ := bs ++ H) (bs' := (p, n) :: (bs ++ H)) (L' := (p, n) :: σ.live) (G := fun _ ↦ False) hs hsub hpre (perm hpre) hc
      (fun _ h ↦ h) (fun _ h ↦ .inl h) (fun _ h ↦ h.elim) ((perm hpre).cons _)
      (fun b hb' ↦ (List.mem_cons.mp hb').elim (fun e ↦ .inr (e ▸ hb)) .inl)
      (new_pairwise hb (fun b h ↦ (perm hpre).mem_iff.mp h) (fun b h ↦ (hpre.2.2.1.2.2 b h).2.2.2.2) hpre.2.2.1.2.1)
      (fun _ h ↦ List.mem_cons_of_mem _ h) hx
  cases h with
  | @malloc S' σ budget sub pc pre back =>
    refine ⟨fun st' i ↦ if i then (reg st'.data .rax, (reg gd .rdi).toNat) :: bs else bs,
      .malloc (call budget sub pre.1 pre.2.2) pc pre.2.1 fun st' bs' hc hcase ↦ ?_⟩
    rcases hcase with ⟨h0, rfl, href⟩ | ⟨hb, hal, rfl⟩
    · refine ⟨⟨false, rfl⟩, fun hx ↦ ?_⟩
      obtain ⟨g', σ', hr, hsim, hl, hrel, hh⟩ := none sub pre.1 (back_shared hc) (hxs _ hx)
      refine ⟨_, hsim, back _ ⟨hr.1, hr.2.1, ⟨σ', hrel, .inl ⟨h0, hl, href⟩, hh⟩, hc.df⟩, base_same pre.1.2.1 pre.1.2.2.1 hs.base sub (fun _ h ↦ h.elim) (shared pre.1) (fun _ _ h ↦ h) hrel⟩
    · refine ⟨⟨true, rfl⟩, fun hx ↦ ?_⟩
      obtain ⟨g', σ', hr, hsim, hl, hrel, hh⟩ := new sub pre.1 (back_shared hc) (new_shared hb) (hxs _ hx)
      refine ⟨_, hsim, back _ ⟨hr.1, hr.2.1, ⟨σ', hrel, .inr ⟨hb.ne, handed_of pre.1.2.1 (perm pre.1) sub
        (fun _ h ↦ .inl h) (new_shared hb) (hx _ List.mem_cons_self) hrel.2.2.1 (hl ▸ List.mem_cons_self), hal, hl⟩, hh⟩, hc.df⟩, base_same pre.1.2.1 pre.1.2.2.1 hs.base sub (fun _ h ↦ h.elim) (shared pre.1) (fun _ _ h ↦ h) hrel⟩
  | @calloc S' σ budget sub pc pre back =>
    refine ⟨fun st' i ↦ if i then (reg st'.data .rax, (reg gd .rdi).toNat * (reg gd .rsi).toNat) :: bs else bs,
      .calloc (call budget sub pre.1 pre.2.2) pc pre.2.1 fun st' bs' hcb ↦ ?_⟩
    obtain ⟨hc, hcase⟩ := hcb
    rcases hcase with ⟨h0, rfl, href⟩ | ⟨hb, hal, hz, rfl⟩
    · refine ⟨⟨false, rfl⟩, fun hx ↦ ?_⟩
      obtain ⟨g', σ', hr, hsim, hl, hrel, hh⟩ := none sub pre.1 (back_shared hc) (hxs _ hx)
      refine ⟨_, hsim, back _ ⟨hr.1, hr.2.1, ⟨σ', ⟨hrel, .inl ⟨h0, hl, href⟩, hh⟩, fun h ↦ absurd h0 h⟩, hc.df⟩, base_same pre.1.2.1 pre.1.2.2.1 hs.base sub (fun _ h ↦ h.elim) (shared pre.1) (fun _ _ h ↦ h) hrel⟩
    · refine ⟨⟨true, rfl⟩, fun hx ↦ ?_⟩
      obtain ⟨g', σ', hr, hsim, hl, hrel, hh⟩ := new sub pre.1 (back_shared hc) (new_shared hb) (hxs _ hx)
      refine ⟨_, hsim, back _ ⟨hr.1, hr.2.1, ⟨σ', ⟨hrel, .inr ⟨hb.ne, handed_of pre.1.2.1 (perm pre.1) sub
        (fun _ h ↦ .inl h) (new_shared hb) (hx _ List.mem_cons_self) hrel.2.2.1 (hl ▸ List.mem_cons_self), hal, hl⟩, hh⟩, fun _ ↦ ⟨?_, fun i hi ↦ ?_⟩⟩, hc.df⟩, base_same pre.1.2.1 pre.1.2.2.1 hs.base sub (fun _ h ↦ h.elim) (shared pre.1) (fun _ _ h ↦ h) hrel⟩
      · exact Nat.lt_trans hb.size (by decide)
      · rw [← hz i hi]
        exact (hsim.rd _ (allocRd_iff.mpr (.inr ⟨_, List.mem_cons_self, range_at _ (by rwa [List.length_replicate] at hi)⟩))).symm
  | @realloc S' σ n0 budget sub pc pre own back =>
    have hp := perm pre.1
    have hb₁ : (reg gd .rdi, n0) ∈ bs ++ H := hp.mem_iff.mp pre.2.1
    have hb₀ : (reg gd .rdi, n0) ∈ bs := (List.mem_append.mp hb₁).resolve_right own
    have he₀ : (bs ++ H).erase (reg gd .rdi, n0) = bs.erase (reg gd .rdi, n0) ++ H := List.erase_append_left _ hb₀
    refine ⟨fun st' i ↦ if i then (reg st'.data .rax, (reg gd .rsi).toNat) :: bs.erase (reg gd .rdi, n0) else bs,
      .realloc (call budget sub pre.1 pre.2.2.2) pc hb₀ rfl pre.2.2.1 fun st' bs' hcase ↦ ?_⟩
    rcases hcase with ⟨h0, hc, rfl, href⟩ | ⟨hc, hb, hal, hby, rfl⟩
    · refine ⟨⟨false, rfl⟩, fun hx ↦ ?_⟩
      obtain ⟨g', σ', hr, hsim, hl, hrel, hh⟩ := none sub pre.1 (back_shared hc) (hxs _ hx)
      refine ⟨_, hsim, back _ ⟨hr.1, hr.2.1, ⟨σ', .inl ⟨h0, hrel, hl, href⟩, hh⟩, hc.df⟩, base_same pre.1.2.1 pre.1.2.2.1 hs.base sub (fun _ h ↦ h.elim) (shared pre.1) (fun _ _ h ↦ h) hrel⟩
    · refine ⟨⟨true, rfl⟩, fun hx ↦ ?_⟩
      obtain ⟨e1, e2, e3, e4⟩ := erase_facts pre.1.2.2.1 hp pre.2.1
      have hnb : NewBlock S R W m ((bs ++ H).erase (reg gd .rdi, n0)) st'.data.dmem (reg st'.data .rax) (reg gd .rsi).toNat := by
        rw [he₀]; exact new_shared hb
      obtain ⟨g', σ', hr, hsim, hl, hrel, hh⟩ := ghost_ret (bs₀ := (bs ++ H).erase (reg gd .rdi, n0))
        (bs' := (reg st'.data .rax, (reg gd .rsi).toNat) :: (bs ++ H).erase (reg gd .rdi, n0))
        (L' := (reg st'.data .rax, (reg gd .rsi).toNat) :: σ.live.erase (reg gd .rdi, n0)) (G := InRange (reg gd .rdi) n0)
        hs sub pre.1 hp (by rw [he₀]; exact back_shared hc) (fun _ h ↦ List.mem_of_mem_erase h) e1 e2 ((hp.erase _).cons _)
        (fun b hb' ↦ (List.mem_cons.mp hb').elim (fun e ↦ .inr (by subst e; exact hnb)) .inl)
        (new_pairwise hnb (fun b h ↦ (hp.erase _).mem_iff.mp h) e4 e3) (fun _ h ↦ List.mem_cons_of_mem _ h) (by rw [he₀]; exact hxs _ hx)
      rw [he₀] at hsim
      refine ⟨_, hsim, back _ ⟨hr.1, hr.2.1, ⟨σ', .inr ⟨hb.ne, hrel, handed_of pre.1.2.1 hp sub e1 hnb (hx _ List.mem_cons_self) hrel.2.2.1
        (hl ▸ List.mem_cons_self), hal, fun i hi ↦ ?_, hl⟩, hh⟩, hc.df⟩, base_same pre.1.2.1 pre.1.2.2.1 hs.base sub (fun _ h ↦ ⟨_, pre.2.1, h⟩) (shared pre.1) (off pre.1 pre.2.1 own) hrel⟩
      have he : bytesOf d (reg gd .rdi) (min n0 (reg gd .rsi).toNat) = bytesOf gd.dmem (reg gd .rdi) (min n0 (reg gd .rsi).toNat) := by
        unfold bytesOf
        refine List.map_congr_left fun j hj ↦ ?_
        rw [show d.get? _ = gd.dmem.get? _ from hs.rd _ (allocRd_iff.mpr (.inr ⟨_, hb₁, range_at _
          (Nat.lt_of_lt_of_le (List.mem_range.mp hj) (Nat.min_le_left _ _))⟩))]
      have hby' : BytesAt st'.data.dmem (reg st'.data .rax) (bytesOf d (reg gd .rdi) (min n0 (reg gd .rsi).toNat)) := hby
      rw [he] at hby'
      rw [← hby' i hi]
      refine (hsim.rd _ (allocRd_iff.mpr (.inr ⟨_, List.mem_cons_self, range_at _ ?_⟩))).symm
      simp only [bytesOf, List.length_map, List.length_range] at hi
      exact Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  | @memalign S' σ budget sub pc pre out back =>
    obtain ⟨⟨hrt, hal, hmap, hnw, hoff, hgo, hpos⟩, hcr⟩ := pre
    have hO : ∀ q, AnyGot q → ¬ InRange (reg gd .rdi) 8 q := fun q ⟨l, hl, hq⟩ h ↦ by
      obtain ⟨i, hi, rfl⟩ := range_idx hq
      exact hgo l hl i hi h
    refine ⟨fun st' i ↦ if i then (BitVec.ofNat 64 (wordOf st'.data.dmem (reg gd .rdi) 8), (reg gd .rdx).toNat) :: bs else bs,
      .memalign (call budget sub hrt hcr) pc hal hpos hnw (fun q hq ↦ ⟨.inr (.inl (out q hq)), ?_⟩) fun st' bs' hc hcase ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := range_idx hq
      exact (hoff i hi).2
    have hpost : ∀ {σ' : RtState} {g' : DataMem}, RtPostRel (ghostRt rt S tb R W X m) S' σ σ' (fun q ↦ False ∨ InRange (reg gd .rdi) 8 q) (fun _ ↦ False) gd
        { st'.data with dmem := g' } → RtPost (ghostRt rt S tb R W X m) S' σ σ' (InRange (reg gd .rdi) 8) gd { st'.data with dmem := g' } :=
      fun h ↦ by
        rwa [show (fun q ↦ False ∨ InRange (reg gd .rdi) 8 q) = InRange (reg gd .rdi) 8 from funext fun _ ↦ false_or _] at h
    rcases hcase with ⟨h0, rfl, hrf⟩ | ⟨h0, p, hw, hb, hal', rfl⟩
    · refine ⟨⟨false, rfl⟩, fun hx ↦ ?_⟩
      obtain ⟨g', σ', hr, hsim, hl, hrel, hh, hown⟩ := ghost_ret_out (bs₀ := bs' ++ H) (bs' := bs' ++ H) (L' := σ.live) (G := fun _ ↦ False) hs sub hrt
        (perm hrt) (back_shared hc) (fun _ h ↦ h) (fun _ h ↦ .inl h) (fun _ h ↦ h.elim) (perm hrt) (fun _ h ↦ .inl h) hrt.2.2.1.2.1 (fun _ h ↦ h)
        (hxs _ hx) hO
      exact ⟨_, hsim, back _ ⟨hr.1, hr.2.1, ⟨σ', hpost hrel, fun q hq ↦ (hown q hq).imp_right False.elim, .inr ⟨h0, hl, hrf⟩, hh⟩, hc.df⟩,
        base_same_out hrt.2.1 hrt.2.2.1 hs.base sub (fun q h ↦ .inr (out q (h.resolve_left id))) (shared hrt) hrel⟩
    · have hpE : BitVec.ofNat 64 (wordOf st'.data.dmem (reg gd .rdi) 8) = p := by rw [hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      refine ⟨⟨true, by simp only [ite_true, hpE]⟩, fun hx ↦ ?_⟩
      have hb' := new_shared (H := H) hb
      obtain ⟨g', σ', hr, hsim, hl, hrel, hh, hown⟩ := ghost_ret_out (bs₀ := bs ++ H) (bs' := (p, (reg gd .rdx).toNat) :: (bs ++ H))
        (L' := (p, (reg gd .rdx).toNat) :: σ.live) (G := fun _ ↦ False) hs sub hrt (perm hrt) (back_shared hc) (fun _ h ↦ h) (fun _ h ↦ .inl h)
        (fun _ h ↦ h.elim) ((perm hrt).cons _) (fun b hb'' ↦ (List.mem_cons.mp hb'').elim (fun e ↦ .inr (e ▸ hb')) .inl)
        (new_pairwise hb' (fun b h ↦ (perm hrt).mem_iff.mp h) (fun b h ↦ (hrt.2.2.1.2.2 b h).2.2.2.2) hrt.2.2.1.2.1)
        (fun _ h ↦ List.mem_cons_of_mem _ h) (hxs _ hx) hO
      exact ⟨_, hsim, back _ ⟨hr.1, hr.2.1, ⟨σ', hpost hrel, fun q hq ↦ (hown q hq).imp_right False.elim, .inl ⟨h0, p,
          wordAt_of hw fun q hq ↦ (hsim.rd q (.inr (.inr (.inl (out q hq))))).symm,
          handed_of hrt.2.1 (perm hrt) sub (fun _ h ↦ .inl h) hb' (hx _ List.mem_cons_self) hrel.2.2.1 (hl ▸ List.mem_cons_self), hb.ne, hal', hl⟩, hh⟩, hc.df⟩,
        base_same_out hrt.2.1 hrt.2.2.1 hs.base sub (fun q h ↦ .inr (out q (h.resolve_left id))) (shared hrt) hrel⟩
  | @free S' σ n budget sub pc pre own back =>
    have hp := perm pre.1
    have hb₀ : (reg gd .rdi, n) ∈ bs := (List.mem_append.mp (hp.mem_iff.mp pre.2.1)).resolve_right own
    have he₀ : (bs ++ H).erase (reg gd .rdi, n) = bs.erase (reg gd .rdi, n) ++ H := List.erase_append_left _ hb₀
    refine ⟨fun _ _ ↦ bs.erase (reg gd .rdi, n), .free (call budget sub pre.1 pre.2.2) pc hb₀ rfl fun st' hc ↦ ?_⟩
    refine ⟨⟨true, rfl⟩, fun hx ↦ ?_⟩
    obtain ⟨e1, e2, e3, e4⟩ := erase_facts pre.1.2.2.1 hp pre.2.1
    obtain ⟨g', σ', hr, hsim, hl, hrel, hh⟩ := ghost_ret (bs₀ := (bs ++ H).erase (reg gd .rdi, n)) (bs' := (bs ++ H).erase (reg gd .rdi, n))
      (L' := σ.live.erase (reg gd .rdi, n)) (G := InRange (reg gd .rdi) n) hs sub pre.1 hp (by rw [he₀]; exact back_shared hc)
      (fun _ h ↦ List.mem_of_mem_erase h) e1 e2 (hp.erase _) (fun _ h ↦ .inl h) e3 (fun _ h ↦ h) (by rw [he₀]; exact hxs _ hx)
    rw [he₀] at hsim
    refine ⟨_, hsim, back _ ⟨hr.1, hr.2.1, ⟨σ', .inr ⟨(pre.1.2.2.1.2.2 _ pre.2.1).2.2.1, hrel, hl⟩, hh⟩, hc.df⟩, base_same pre.1.2.1 pre.1.2.2.1 hs.base sub (fun _ h ↦ ⟨_, pre.2.1, h⟩) (shared pre.1) (off pre.1 pre.2.1 own) hrel⟩

end

end

end ProverAsm.Runtime
