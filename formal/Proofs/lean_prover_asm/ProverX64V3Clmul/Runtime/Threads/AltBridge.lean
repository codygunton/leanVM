import ProverX64V3Clmul.Runtime.Threads.AltLib
import ProverX64V3Clmul.Runtime.Threads.Design.X64
import ProverX64V3Clmul.Runtime.Threads.Site.Witness
import ProverAsm.Runtime.X64.Hrk.Contract

/-!
# From the thread model's library calls to the other library's contracts (BETWEEN-ALTLIB, item 4)

The footprint proof replays, at the other library (`AltLib.rtC`), the calls that thread 0 makes in the real run. A
real call is a step of the thread model: an answer of `LibCalls.call`, which `LibContracts` describes (`LibCallAt` and
each function's post, on the library's state `g`). Here each such answer, stripped, is shown to be a post of the
sequential contract at the counter runtime's state, one contract family at a time:

- `allocated_of_lib`: `malloc` (`AllocCallIn`'s `malloc` case: `LibCallAt` with the `errno` word as its write, and
  `Handed`);
- `freePost_of_lib`: `free` (`AllocCallIn`'s `free` case: the old block as its write and release).

What each takes from the real run besides the answer: the library owns nothing of the stripped bytes after the call
(`Between.own`, the library owning no byte of thread 0's), nor of the call's stack; the caller's `errno` word is among
the other library's bytes `O`; the block's size that `gs i` names is the library's (`AllocCalls`: a block's size is told
by its address, and thread 0's held blocks are live in the library's state); the real memory maps nothing in the
non-canonical range (`NoNonCanonical`, the draft assumption).
-/

namespace ProverAsm.Threads.AltLib

open NativeRustcX64 NativeRustc ProverAsm.Runtime ProverAsm.Threads.X64

variable [Host] {G : Type} {C : LibCalls G} {rt : Runtime} {g g' : G} {m m' : MachineData} {a a' : DataMem}
  {B : G → BitVec 64 → Nat → Prop} {tb off : BitVec 64} {W W' O : BitVec 64 → Prop} {S Bb L n : Nat} {cur τ : BitVec 64} {gs : Nat → RtState} {M : Nat}
  {hτ : ∀ i q, InRange τ L q → (gs i).own q} {i : Nat}

omit [Host] in
/-- The library's stack, `rt.budget` bytes below RSP, is within the contract's `S` bytes, when `S` is at least the
budget and RSP has `S` bytes below it. -/
theorem scratch_mono {b : Nat} {q : BitVec 64} (hb : b ≤ S) (hS : S ≤ (rspOf m).toNat) (h : scratch m b q) :
    scratch m S q := by
  unfold scratch InRange at h ⊢
  have hr := (rspOf m).isLt
  have hq := q.isLt
  have key : ∀ x y : BitVec 64, (x - y).toNat =
      if y.toNat ≤ x.toNat then x.toNat - y.toNat else 2 ^ 64 - y.toNat + x.toNat := fun x y ↦ by
    have := x.isLt
    have := y.isLt
    rw [BitVec.toNat_sub]
    split <;> omega
  have hb' : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hS' : (BitVec.ofNat 64 S).toNat = S := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [key, key, hb'] at h
  rw [key, key, hS']
  split at h <;> split at h <;> split <;> split <;> omega

/-- **A real `malloc`, stripped, is an allocation at the counter runtime.** From the thread model's answer of a call of
`malloc(n)` (`LibCallAt`'s return: memory kept off the stack, the `errno` word and the library's bytes, mapped bytes
kept off the library's after the call, the hole kept; `malloc`'s post: a handed block, aligned), the library's stack
within the contract's, the `errno` word among the other library's bytes, the stack none of the library's, the block's
size and place those of a live block (`hsz`), and the strip's premises (`allocated_strip`). -/
theorem allocated_of_lib
    (hret : SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun _ ↦ InRange (tb + off) 4) m q ∨ C.own g q ∨
        C.own g' q) ∧ SavedOff (fun q ↦ C.own g' q ∨ False) m m' ∧ HoleKept m m')
    (herr : ∀ q, InRange (tb + off) 4 q → O q)
    (hpost : reg m' .rax ≠ 0 → X64.Handed C B (fun _ ↦ False) g g' m' (reg m' .rax) n ∧
      MallocAligned n (reg m' .rax))
    (hSb : rt.budget ≤ S) (hSr : S ≤ (rspOf m).toNat) (hstk : ∀ q, scratchRet m S q → ¬ C.own g q)
    (hsz : 0 < n ∧ n < 2 ^ 61 ∧ (reg m' .rax).toNat + n < 2 ^ 64)
    (hhole : HoleUnmapped m.dmem) (hOh : ∀ q, O q → ¬ InHole q)
    (hOnew : ∀ q, O q → (m'.dmem.get? q).isSome → (m.dmem.get? q).isSome ∧ ¬ C.own g q)
    (hs : Strip (C.own g) W O m.dmem a) (hs' : Strip (C.own g') W' O m'.dmem a') (hWW : ∀ q, W' q → W q ∨ False)
    (hnW : reg m' .rax ≠ 0 → ∀ j < n, ¬ W' (reg m' .rax + BitVec.ofNat 64 j))
    (hno : ∀ q, ¬ O q → (a.get? q).isSome → ¬ C.own g' q) (hown : ∀ j, (gs j).own = O)
    (hpre : RtPre (rtC Bb L cur τ gs M hτ) S (gs i) { m with dmem := a })
    (hlive0 : reg m' .rax = 0 → (gs (i + 1)).live = (gs i).live)
    (hlive : reg m' .rax ≠ 0 → (gs (i + 1)).live = (reg m' .rax, n) :: (gs i).live)
    (hth : SameThreads (gs i) (gs (i + 1))) (hinv : (rtC Bb L cur τ gs M hτ).Inv (gs (i + 1)) a') :
    Allocated (rtC Bb L cur τ gs M hτ) S (gs i) (gs (i + 1)) { m with dmem := a } { m' with dmem := a' }
      (reg m' .rax) n (MallocAligned n) True := by
  refine allocated_strip (Wr := libWr rt (fun _ ↦ InRange (tb + off) 4) m) (RealRet.ofLib ⟨hret.1, hret.2.1⟩)
    (fun q h ↦ h.imp (scratch_mono hSb hSr) (herr q)) hret.2.2 ?_ hsz hhole hOh hOnew hs hs' hWW hnW hno hown
    hpre hlive0 hlive hth hinv
  by_cases h0 : reg m' .rax = 0
  · exact .inl ⟨h0, trivial⟩
  · obtain ⟨⟨-, -, hb, hm, hw⟩, hal⟩ := hpost h0
    exact .inr ⟨h0, hm, hw, fun j hj ↦ ⟨.inl ((hb j hj).1.resolve_right id), (hb j hj).2,
      fun hsc ↦ hstk _ hsc ((hb j hj).1.resolve_right id)⟩, hal⟩

/-- **A real `free`, stripped, is a `free` at the counter runtime.** From the thread model's answer of a call of
`free(p)` (`LibCallAt`'s return, the old block its write and its release), the old block being the block `(p, n)` that
`gs i` names (`hblk`: the sizes aligned by `AllocCalls`), the library's stack within the contract's, and the strip's
premises (`freePost_strip`). -/
theorem freePost_of_lib
    (hret : SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (oldBlk B g) m q ∨ C.own g q ∨ C.own g' q) ∧
      SavedOff (fun q ↦ C.own g' q ∨ oldBlk B g m q) m m' ∧ HoleKept m m')
    (hblk : ∀ q, oldBlk B g m q ↔ (reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q))
    (hSb : rt.budget ≤ S) (hSr : S ≤ (rspOf m).toNat)
    (hhole : HoleUnmapped m.dmem) (hOh : ∀ q, O q → ¬ InHole q)
    (hs : Strip (C.own g) W O m.dmem a) (hs' : Strip (C.own g') W' O m'.dmem a')
    (hWW : ∀ q, W' q → W q ∨ (reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q))
    (hno : ∀ q, ¬ O q → (a.get? q).isSome → ¬ (reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) → ¬ C.own g' q)
    (hown : ∀ j, (gs j).own = O)
    (hpre : FreePre (rtC Bb L cur τ gs M hτ) S (gs i) n { m with dmem := a })
    (hlive0 : reg m .rdi = 0 → (gs (i + 1)).live = (gs i).live)
    (hlive : reg m .rdi ≠ 0 → (gs (i + 1)).live = (gs i).live.erase (reg m .rdi, n))
    (hth : SameThreads (gs i) (gs (i + 1))) (hinv : (rtC Bb L cur τ gs M hτ).Inv (gs (i + 1)) a') :
    FreePost (rtC Bb L cur τ gs M hτ) S (gs i) n { m with dmem := a } { m' with dmem := a' } := by
  have he : oldBlk B g m = fun q ↦ reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q := funext fun q ↦ propext (hblk q)
  have hR : RealRet (C.own g) (C.own g') (libWr rt (oldBlk B g) m) (oldBlk B g m) m m' :=
    RealRet.ofLib ⟨hret.1, hret.2.1⟩
  rw [he] at hR
  refine freePost_strip hR (fun q h ↦ ?_) hret.2.2 hhole hOh hs hs' hWW hno hown hpre hlive0 hlive hth hinv
  rcases h with h | h
  · exact .inl (scratch_mono hSb hSr h)
  · exact .inr (.inl ((hblk q).1 h))

/-- **A real `realloc`, stripped, is a `realloc` at the counter runtime.** From the thread model's answer of a call of
`realloc(p, n)` (`LibCallAt`'s return, writing the old block or the `errno` word, releasing nothing; on a failure the
old block unchanged, on a success a handed block holding the old block's first bytes), the old block being `(p, n0)`
of `gs i` (`hblk`), the `errno` word among the other library's bytes, the stack none of the library's, the new block's
size and place those of a live block (`hsz`), and the strip's premises (`realloc_strip`). -/
theorem realloc_of_lib {n0 : Nat} {why : Prop}
    (hret : SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun m q ↦ oldBlk B g m q ∨ InRange (tb + off) 4 q) m q ∨
        C.own g q ∨ C.own g' q) ∧ SavedOff (fun q ↦ C.own g' q ∨ False) m m' ∧ HoleKept m m')
    (hblk : ∀ q, oldBlk B g m q ↔ InRange (reg m .rdi) n0 q) (herr : ∀ q, InRange (tb + off) 4 q → O q)
    (hfail : reg m' .rax = 0 → why ∧ ∀ i < n0, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) =
      m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i))
    (hpost : reg m' .rax ≠ 0 → X64.Handed C B (InRange (reg m .rdi) n0) g g' m' (reg m' .rax) (reg m .rsi).toNat ∧
      MallocAligned (reg m .rsi).toNat (reg m' .rax) ∧
      BytesAt m'.dmem (reg m' .rax) (bytesOf m.dmem (reg m .rdi) (min n0 (reg m .rsi).toNat)))
    (hSb : rt.budget ≤ S) (hSr : S ≤ (rspOf m).toNat) (hstk : ∀ q, scratchRet m S q → ¬ C.own g q)
    (hold : ∀ j < (reg m .rsi).toNat, InRange (reg m .rdi) n0 (reg m' .rax + BitVec.ofNat 64 j) →
      ¬ scratchRet m S (reg m' .rax + BitVec.ofNat 64 j))
    (hsz : 0 < (reg m .rsi).toNat ∧ (reg m .rsi).toNat < 2 ^ 61 ∧ (reg m' .rax).toNat + (reg m .rsi).toNat < 2 ^ 64)
    (hhole : HoleUnmapped m.dmem) (hOh : ∀ q, O q → ¬ InHole q)
    (hOnew : ∀ q, O q → (m'.dmem.get? q).isSome → (m.dmem.get? q).isSome ∧ ¬ C.own g q)
    (hs : Strip (C.own g) W O m.dmem a) (hs' : Strip (C.own g') W' O m'.dmem a')
    (hWW : ∀ q, W' q → W q ∨ (reg m' .rax ≠ 0 ∧ InRange (reg m .rdi) n0 q))
    (hnW : reg m' .rax ≠ 0 → ∀ j < (reg m .rsi).toNat, ¬ W' (reg m' .rax + BitVec.ofNat 64 j))
    (hno : ∀ q, ¬ O q → (a.get? q).isSome → ¬ (reg m' .rax ≠ 0 ∧ InRange (reg m .rdi) n0 q) → ¬ C.own g' q)
    (hown : ∀ j, (gs j).own = O)
    (hpre : RtPre (rtC Bb L cur τ gs M hτ) S (gs i) { m with dmem := a } ∧ (reg m .rdi, n0) ∈ (gs i).live)
    (hlive0 : reg m' .rax = 0 → (gs (i + 1)).live = (gs i).live)
    (hlive : reg m' .rax ≠ 0 → (gs (i + 1)).live =
      (reg m' .rax, (reg m .rsi).toNat) :: (gs i).live.erase (reg m .rdi, n0))
    (hth : SameThreads (gs i) (gs (i + 1))) (hinv : (rtC Bb L cur τ gs M hτ).Inv (gs (i + 1)) a') :
    (∃ σ', ((reg m' .rax = 0 ∧ RtPost (rtC Bb L cur τ gs M hτ) S (gs i) σ' (fun _ ↦ False) { m with dmem := a }
        { m' with dmem := a' } ∧ σ'.live = (gs i).live ∧ why) ∨
      (reg m' .rax ≠ 0 ∧ RtPostRel (rtC Bb L cur τ gs M hτ) S (gs i) σ' (InRange (reg m .rdi) n0)
          (InRange (reg m .rdi) n0) { m with dmem := a } { m' with dmem := a' } ∧
        Handed S (gs i) σ' (InRange (reg m .rdi) n0) { m with dmem := a } { m' with dmem := a' } (reg m' .rax)
          (reg m .rsi).toNat ∧
        MallocAligned (reg m .rsi).toNat (reg m' .rax) ∧
        BytesAt a' (reg m' .rax) (bytesOf a (reg m .rdi) (min n0 (reg m .rsi).toNat)) ∧
        σ'.live = (reg m' .rax, (reg m .rsi).toNat) :: (gs i).live.erase (reg m .rdi, n0))) ∧
      HoleKept { m with dmem := a } { m' with dmem := a' }) := by
  have hwr : ∀ q, libWr rt (fun m q ↦ oldBlk B g m q ∨ InRange (tb + off) 4 q) m q →
      scratch m S q ∨ InRange (reg m .rdi) n0 q ∨ O q := fun q h ↦ by
    rcases h with h | h | h
    · exact .inl (scratch_mono hSb hSr h)
    · exact .inr (.inl ((hblk q).1 h))
    · exact .inr (.inr (herr q h))
  refine realloc_strip (Wr := fun q ↦ libWr rt (fun m q ↦ oldBlk B g m q ∨ InRange (tb + off) 4 q) m q ∧
      (reg m' .rax = 0 → ¬ InRange (reg m .rdi) n0 q)) (fun h0 ↦ ⟨⟨hret.2.1.1, fun q hq ↦ hret.2.1.2 q fun h ↦ hq
        (h.elim (.inr ∘ .inl) False.elim), fun q hq ↦ ?_⟩, fun q h ↦ (hwr q h.1).elim .inl fun h' ↦ h'.elim
          (fun h'' ↦ (h.2 h0 h'').elim) .inr⟩)
    (fun _ ↦ ⟨⟨hret.2.1.1, fun q hq ↦ hret.2.1.2 q fun h ↦ hq (h.elim (.inr ∘ .inl) False.elim), fun q hq ↦
        hret.1 q fun h ↦ hq (h.elim (fun h ↦ .inl ⟨h, fun h0' ↦ absurd h0' ‹_›⟩) fun h ↦ .inr (h.elim .inl (.inr ∘ .inl)))⟩,
      fun q h ↦ hwr q h.1⟩)
    hret.2.2 ?_ hsz hhole hOh hOnew hs hs' hWW hnW hno hown hpre hlive0 hlive hth hinv
  · -- On a failure the old block is as it was; elsewhere memory is kept off the writes and the library's.
    by_cases hb : InRange (reg m .rdi) n0 q
    · obtain ⟨i', hi', rfl⟩ : ∃ i' < n0, q = reg m .rdi + BitVec.ofNat 64 i' :=
        ⟨(q - reg m .rdi).toNat, hb, by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
      exact (hfail h0).2 i' hi'
    · exact hret.1 q fun h ↦ hq (h.elim (fun h ↦ .inl ⟨h, fun _ ↦ hb⟩) fun h ↦ .inr (h.elim .inl (.inr ∘ .inl)))
  · by_cases h0 : reg m' .rax = 0
    · exact .inl ⟨h0, (hfail h0).1⟩
    · obtain ⟨⟨-, -, hb, hm, hw⟩, hal, hby⟩ := hpost h0
      refine .inr ⟨h0, hm, hw, fun j hj ↦ ⟨?_, (hb j hj).2, ?_⟩, hal, hby⟩
      · rcases (hb j hj).1 with h | h
        · exact .inl h
        · exact .inr (.inr h)
      · rcases (hb j hj).1 with h | h
        · exact fun hsc ↦ hstk _ hsc h
        · exact hold j hj h

/-! ## The calls with no state of the runtime's: `memcpy`, `memmove`, `memset`, `bcmp`, `__errno_location`,
`__tls_get_addr`

These calls leave the library's state as it was (`MemCalls`, `ErrnoCallIn`, `TlsCall`), so the stripped bytes are the
same before and after the call (`own`, `W`). The other library's bytes `O` are kept by the replay (`hO`), but for
`__tls_get_addr`, which may move the counter as an allocation does. -/

section NoState

omit [Host] in
/-- Two strips with the same stripped bytes agree off `O` where the real memories agree. -/
theorem strip_eq {own : BitVec 64 → Prop} {d d' : DataMem} (hs : Strip own W O d a) (hs' : Strip own W O d' a')
    {q : BitVec 64} (hO : ¬ O q) (he : ¬ (own q ∨ W q) → d'.get? q = d.get? q) : a'.get? q = a.get? q := by
  by_cases hw : own q ∨ W q
  · rw [(hs' q hO).1 hw, (hs q hO).1 hw]
  · rw [(hs' q hO).2 hw, (hs q hO).2 hw, he hw]

omit [Host] in
/-- **A call that changes only `R` and the library's bytes, stripped, changes only `R`** and keeps every mapped byte
mapped, the library's bytes and the stripped ones being the same before and after it and the other library's kept. -/
theorem keep_strip {own R : BitVec 64 → Prop} (hso : SameOutside m.dmem m'.dmem fun q ↦ R q ∨ own q)
    (hk : KeptOff own m.dmem m'.dmem) (hs : Strip own W O m.dmem a) (hs' : Strip own W O m'.dmem a')
    (hO : ∀ q, O q → a'.get? q = a.get? q) : SameOutside a a' R ∧ Kept a a' := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases hOq : O q
    · exact hO q hOq
    · exact strip_eq hs hs' hOq fun hw ↦ hso q fun h ↦ h.elim hq fun h ↦ hw (.inl h)
  · by_cases hOq : O q
    · rw [hO q hOq]; exact hq
    · obtain ⟨hw, ha⟩ := hs.real hOq hq
      rw [(hs' q hOq).2 hw]
      exact hk q (fun h ↦ hw (.inl h)) (by rw [← ha]; exact hq)

omit [Host] in
/-- The little-endian number of bytes that agree. -/
theorem wordOf_congr {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (hs : ∀ q, InRange p n q → d'.get? q = d.get? q) : wordOf d' p n = wordOf d p n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hs _ (inRange_add (List.mem_range.mp hi))]

open ProverAsm.Threads.Site in
omit [Host] in
/-- **A copy, stripped, is a copy** (`memcpy`, `memmove` and `memset`: `CopyPost`): the real return, the stripped
memories agreeing with the real ones on the destination and the stack (`hag` before the call, `hag'` after it), the
other library's bytes off them kept (`hO`) and the bytes copied the same (`hbs`), gives the return from the stripped
memory to the stripped one after it. The witness of `UpToScratch` is `copy_end`'s merge, which is the stripped memory
after the call. -/
theorem copy_strip {own : BitVec 64 → Prop} {st' : MachineState} {bs : DataMem → List UInt8}
    (hst : StackOk m S) (hnw : NoWrap (reg m .rdi) (reg m .rdx).toNat)
    (hr : RetOf (fun m m' ↦ UpToScratch S (CopyPost bs) m m' ∧ m'.df = false) m st')
    (hs : Strip own W O m.dmem a) (hs' : Strip own W O st'.data.dmem a')
    (hag : ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratchRet m S q → a.get? q = m.dmem.get? q)
    (hag' : ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → a'.get? q = st'.data.dmem.get? q)
    (hO : ∀ q, O q → ¬ (InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q) → a'.get? q = a.get? q)
    (hbs : bs m.dmem = bs a) (hlen : (bs a).length = (reg m .rdx).toNat) :
    RetOf (fun m m' ↦ UpToScratch S (CopyPost bs) m m' ∧ m'.df = false) { m with dmem := a }
      ⟨{ st'.data with dmem := a' }, st'.pc⟩ := by
  have hst0 : StackOk { m with dmem := a } S := stack_tr hst fun q hq ↦ (hag q (.inr hq)).symm
  obtain ⟨h1, h2⟩ := copy_end (m := { m with dmem := a }) (d := m.dmem) hst0 hnw hag hbs hlen hr
  -- `copy_end`'s merge is the stripped memory after the call.
  have hmem : (merged { m with dmem := a } S st').data.dmem = a' := by
    apply Std.ExtHashMap.ext_getElem?
    intro q
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    by_cases hc : InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q
    · rw [(h2 q).1 hc, hag' q hc]
    · obtain ⟨hm1, hm2⟩ := (h2 q).2 hc
      rw [hm1]
      by_cases hOq : O q
      · exact (hO q hOq hc).symm
      · exact (strip_eq hs hs' hOq fun _ ↦ hm2).symm
  have he : merged { m with dmem := a } S st' = ⟨{ st'.data with dmem := a' }, st'.pc⟩ := by
    rw [← hmem]; rfl
  exact he ▸ h1

omit [Host] in
/-- **`memcpy`, stripped** (`copy_strip`): the stripped memory agreeing with the real one on the source too. -/
theorem memcpy_strip {own : BitVec 64 → Prop} {st' : MachineState} (hst : StackOk m S)
    (hnw : NoWrap (reg m .rdi) (reg m .rdx).toNat)
    (hr : RetOf (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false) m st')
    (hs : Strip own W O m.dmem a) (hs' : Strip own W O st'.data.dmem a')
    (hag : ∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ InRange (reg m .rdi) (reg m .rdx).toNat q ∨
      scratchRet m S q → a.get? q = m.dmem.get? q)
    (hag' : ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → a'.get? q = st'.data.dmem.get? q)
    (hO : ∀ q, O q → ¬ (InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q) → a'.get? q = a.get? q) :
    RetOf (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false) { m with dmem := a }
      ⟨{ st'.data with dmem := a' }, st'.pc⟩ :=
  copy_strip (bs := fun dm ↦ bytesOf dm (reg m .rsi) (reg m .rdx).toNat) hst hnw hr hs hs'
    (fun q hq ↦ hag q (.inr hq)) hag' hO (Site.bytesOf_tr fun i hi ↦ hag _ (.inl (inRange_add hi)))
    (by simp [bytesOf])

omit [Host] in
/-- **`memmove`, stripped**, as `memcpy`. -/
theorem memmove_strip {own : BitVec 64 → Prop} {st' : MachineState} (hst : StackOk m S)
    (hnw : NoWrap (reg m .rdi) (reg m .rdx).toNat)
    (hr : RetOf (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false) m st')
    (hs : Strip own W O m.dmem a) (hs' : Strip own W O st'.data.dmem a')
    (hag : ∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ InRange (reg m .rdi) (reg m .rdx).toNat q ∨
      scratchRet m S q → a.get? q = m.dmem.get? q)
    (hag' : ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → a'.get? q = st'.data.dmem.get? q)
    (hO : ∀ q, O q → ¬ (InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q) → a'.get? q = a.get? q) :
    RetOf (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false) { m with dmem := a }
      ⟨{ st'.data with dmem := a' }, st'.pc⟩ :=
  copy_strip (bs := fun dm ↦ bytesOf dm (reg m .rsi) (reg m .rdx).toNat) hst hnw hr hs hs'
    (fun q hq ↦ hag q (.inr hq)) hag' hO (Site.bytesOf_tr fun i hi ↦ hag _ (.inl (inRange_add hi)))
    (by simp [bytesOf])

omit [Host] in
/-- **`memset`, stripped** (`copy_strip`). -/
theorem memset_strip {own : BitVec 64 → Prop} {st' : MachineState} (hst : StackOk m S)
    (hnw : NoWrap (reg m .rdi) (reg m .rdx).toNat)
    (hr : RetOf (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false) m st')
    (hs : Strip own W O m.dmem a) (hs' : Strip own W O st'.data.dmem a')
    (hag : ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratchRet m S q → a.get? q = m.dmem.get? q)
    (hag' : ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → a'.get? q = st'.data.dmem.get? q)
    (hO : ∀ q, O q → ¬ (InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q) → a'.get? q = a.get? q) :
    RetOf (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false) { m with dmem := a }
      ⟨{ st'.data with dmem := a' }, st'.pc⟩ :=
  copy_strip (bs := fun _ ↦ List.replicate (reg m .rdx).toNat (UInt8.ofNat (reg m .rsi).toNat)) hst hnw hr hs hs'
    hag hag' hO rfl (by simp)

omit [Host] in
/-- **`bcmp`, stripped**: the stripped memories agreeing with the real ones on the two strings and the stack (`hag`)
and on the stack after the call (`hag'`), the other library's bytes off the stack kept (`hO`). -/
theorem bcmp_strip {own : BitVec 64 → Prop} {st' : MachineState} (hst : StackOk m S)
    (hr : RetOf (fun m m' ↦ BcmpPost S m m' ∧ m'.df = false) m st')
    (hs : Strip own W O m.dmem a) (hs' : Strip own W O st'.data.dmem a')
    (hag : ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ InRange (reg m .rsi) (reg m .rdx).toNat q ∨
      scratchRet m S q → a.get? q = m.dmem.get? q)
    (hag' : ∀ q, scratch m S q → a'.get? q = st'.data.dmem.get? q)
    (hO : ∀ q, O q → ¬ scratch m S q → a'.get? q = a.get? q) :
    RetOf (fun m m' ↦ BcmpPost S m m' ∧ m'.df = false) { m with dmem := a }
      ⟨{ st'.data with dmem := a' }, st'.pc⟩ := by
  obtain ⟨hpc, hrsp, ⟨hiff, hso, hregs, hk⟩, hdf⟩ := hr
  have hso' : SameOutside a a' (scratch m S) := fun q hq ↦ by
    by_cases hOq : O q
    · exact hO q hOq hq
    · exact strip_eq hs hs' hOq fun _ ↦ hso q hq
  have hk' : Kept a a' := fun q hq ↦ by
    by_cases hsc : scratch m S q
    · rw [hag' q hsc]
      exact hk q (by rw [← hag q (.inr (.inr (Site.scratch_ret_w hsc)))]; exact hq)
    · by_cases hOq : O q
      · rw [hO q hOq hsc]; exact hq
      · obtain ⟨hw, ha⟩ := hs.real hOq hq
        rw [(hs' q hOq).2 hw]
        exact hk q (by rw [← ha]; exact hq)
  have hret : retOf { m with dmem := a } = retOf m :=
    ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ hag _ (.inr (.inr (Site.slot_in hst hj)))
  refine ⟨hpc.trans hret.symm, hrsp, ⟨?_, hso', hregs, hk'⟩, hdf⟩
  show (reg st'.data .rax).setWidth 32 = 0 ↔ bytesOf a (reg m .rdi) (reg m .rdx).toNat =
    bytesOf a (reg m .rsi) (reg m .rdx).toNat
  rw [Site.bytesOf_tr (dm := m.dmem) fun i hi ↦ (hag _ (.inl (inRange_add hi))).symm,
    Site.bytesOf_tr (dm := m.dmem) (a := reg m .rsi) fun i hi ↦ (hag _ (.inr (.inl (inRange_add hi)))).symm]
  exact hiff

omit [Host] in
/-- **`__errno_location`, stripped, meets `ErrnoLocationSpec` at the counter runtime for `gs i`**, with the word `e`
the real one: from the thread model's return (`ErrnoCallIn`: nothing of the caller's written but the stack, the
library's state kept, RAX `e`), the word among the other library's bytes, mapped after the call in the stripped
memory and not wrapping, and the strip's premises. -/
theorem errno_of_lib {e : BitVec 64}
    (hret : SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun _ _ ↦ False) m q ∨ C.own g q ∨ C.own g q) ∧
      SavedOff (fun q ↦ C.own g q ∨ False) m m')
    (hrax : reg m' .rax = e) (hSb : rt.budget ≤ S) (hSr : S ≤ (rspOf m).toNat)
    (hs : Strip (C.own g) W O m.dmem a) (hs' : Strip (C.own g) W O m'.dmem a')
    (hO : ∀ q, O q → a'.get? q = a.get? q) (herr : ∀ q, InRange e 4 q → O q) (hown : (gs i).own = O)
    (hem : Mapped a' e 4) (hew : NoWrap e 4) :
    NoEffectPost S { m with dmem := a } { m' with dmem := a' } ∧ reg m' .rax = e ∧
      Hrk.ErrnoOwned (gs i) a' e := by
  obtain ⟨hso, hk⟩ := keep_strip (R := scratch m S)
    (fun q hq ↦ hret.1 q fun h ↦ hq (h.elim (fun h ↦ .inl (h.elim (scratch_mono hSb hSr) fun h ↦ False.elim h))
      fun h ↦ .inr (h.elim id id)))
    (fun q hq ↦ hret.2.2 q fun h ↦ hq (h.elim id False.elim)) hs hs' hO
  exact ⟨⟨hso, hret.2.1, hk⟩, hrax, hem, hew, fun j hj ↦ by rw [hown]; exact herr _ (inRange_add hj)⟩

/-- **`__tls_get_addr`, stripped, meets `TlsGetAddrSpec` at the counter runtime for `gs i`**, with the thread's real
block `tb`: from the thread model's return (`TlsCall`: RAX `tb` plus the offset in the `tls_index`, the caller's bytes
changed only on the stack and the `errno` word, the library's state kept), the `errno` word among the other library's
bytes, the `tls_index`'s offset none of the stripped or the other library's, and the strip's premises; the next state
keeps the live blocks (the counter may move, as at an allocation). -/
theorem tls_of_lib
    (hret : reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧
      SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun _ ↦ InRange (tb + off) 4) m q ∨ C.own g q) ∧
      SavedOff (C.own g) m m' ∧ HoleKept m m')
    (herr : ∀ q, InRange (tb + off) 4 q → O q) (hSb : rt.budget ≤ S) (hSr : S ≤ (rspOf m).toNat)
    (hidx : ∀ q, InRange (reg m .rdi + 8#64) 8 q → ¬ O q ∧ ¬ (C.own g q ∨ W q))
    (hhole : HoleUnmapped m.dmem) (hOh : ∀ q, O q → ¬ InHole q)
    (hs : Strip (C.own g) W O m.dmem a) (hs' : Strip (C.own g) W O m'.dmem a') (hown : ∀ j, (gs j).own = O)
    (hpre : RtPre (rtC Bb L cur τ gs M hτ) S (gs i) { m with dmem := a })
    (hlive : (gs (i + 1)).live = (gs i).live)
    (hth : SameThreads (gs i) (gs (i + 1))) (hinv : (rtC Bb L cur τ gs M hτ).Inv (gs (i + 1)) a') :
    ∃ σ', RtPost (rtC Bb L cur τ gs M hτ) S (gs i) σ' (fun _ ↦ False) { m with dmem := a }
        { m' with dmem := a' } ∧ σ'.live = (gs i).live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf a (reg m .rdi + 8#64) 8) ∧
      HoleKept { m with dmem := a } { m' with dmem := a' } := by
  obtain ⟨hrax, hso, hsv, hk⟩ := hret
  obtain ⟨-, -, hla, -, hgot, hgs⟩ := hpre
  have hR : RealRet (C.own g) (C.own g) (libWr rt (fun _ ↦ InRange (tb + off) 4) m) (fun _ ↦ False) m m' :=
    RealRet.ofLib ⟨fun q hq ↦ hso q fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inl h)),
      hsv.1, fun q hq ↦ hsv.2 q fun h ↦ hq (.inl h)⟩
  refine ⟨gs (i + 1), rtPostRel_strip hR (fun q h ↦ h.elim (fun h ↦ .inl (scratch_mono hSb hSr h))
      fun h ↦ .inr (.inr (herr q h))) hs hs' (fun _ h ↦ .inl h)
      (fun q hOq hm _ ho ↦ (hs.real hOq hm).1 (.inl ho)) hown hla hgot hgs
      (by rw [hlive]; exact List.Sublist.refl _) (fun _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h) hth hinv, hlive, ?_,
    holeKept_strip hk hhole hOh hs'⟩
  rw [hrax, wordOf_congr (d := m.dmem) fun q hq ↦ (hs q (hidx q hq).1).2 (hidx q hq).2]

end NoState

end ProverAsm.Threads.AltLib
