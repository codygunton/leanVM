import ProverX64V3Clmul.Runtime.Threads.AltLib
import ProverX64V3Clmul.Runtime.Threads.Design.X64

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
    (hOlow : ∀ q, O q → 2 ^ 56 ≤ q.toNat ∧ q.toNat < 2 ^ 64 - 2 ^ 56)
    (hlow : ∀ q, (m'.dmem.get? q).isSome → ¬ (2 ^ 56 ≤ q.toNat ∧ q.toNat < 2 ^ 64 - 2 ^ 56))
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
    (fun q h ↦ h.imp (scratch_mono hSb hSr) (herr q)) hret.2.2 ?_ hsz hhole hOh hOlow hlow hs hs' hWW hnW hno hown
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

end ProverAsm.Threads.AltLib
