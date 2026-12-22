module

public import ProverAsm.Ntt.X64.RebuildNext.Cuts
public import ProverAsm.Contract.Commit.RebuildNext
public import Elf.X64.Sym.Cfg.Rt
public import NativeRustcProverX64.Transcript.Proof.Common

/-!
# `next`, x86v3clmul: the call, its facts, words in memory, the model's run

A call (`Call`) and the entry's facts by name (`Entry`); the outer memory `Out` (the runtime's,
the scratch stack below the frame); words in memory as the environment loads them (`usize_load`)
and as a leaf stores them (`usize_of_bytes`); the model's first run as the scan finds it
(`firstRun_eq`).
-/

namespace ProverAsm.Ntt.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Commit.RebuildNext ProverAsm.Model.Ntt
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Words -/

theorem len_wordBytes (w : UInt64) : (wordBytes w).length = 8 := by simp [wordBytes]

/-- A `usize` where memory did not change. -/
theorem UsizeAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {v : Nat}
    (h : UsizeAt d a v) (hs : SameOutside d d' R) (hR : ∀ i < 8, ¬R (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a v :=
  ⟨h.1, fun i hi => (hs _ (hR i (by simpa [len_wordBytes] using hi))).trans (h.2 i hi)⟩

/-- A `usize` is mapped. -/
theorem UsizeAt.mapped {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) :
    Mapped d a 8 := fun i hi => by
  rw [h.2 i (by simpa [len_wordBytes] using hi)]
  rfl

/-- **A `usize` the environment loads**. -/
theorem usize_load [Kraken.Labels] {env : Env} {r o v : Nat}
    (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) v) :
    env.load r o 8 = BitVec.ofNat 64 v := by
  rw [NativeRustcProverX64.Transcript.load_word h.2]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt h.1]

/-- **The `usize` of a word's bytes.** -/
theorem usize_of_bytes {d : DataMem} {a w : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf w i)) : UsizeAt d a w.toNat := by
  refine ⟨w.isLt, fun i hi => ?_⟩
  have hw : w.toNat.toUInt64.toBitVec = w := by
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [NativeRustcProverX64.Transcript.wordBytes_toBitVec, hw, List.length_map,
    List.length_range] at hi ⊢
  rw [h i hi, List.getElem_map, List.getElem_range]

/-! ## The call -/

/-- A call of `next`: the runtime and `malloc`'s stack, the runtime's state, the iterator, `g`,
`next`, the entry state. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  x : Iter
  g : Nat
  next : Nat
  m0 : MachineData

namespace Call

/-- The call's stack. -/
abbrev n (c : Call) : Nat := nextStack c.S

/-- The result's address. -/
abbrev out (c : Call) : BitVec 64 := reg c.m0 .rdi

/-- The iterator's address. -/
abbrev it (c : Call) : BitVec 64 := reg c.m0 .rsi

/-- The frame's base, `frameSize` below the entry's RSP. -/
abbrev base (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The slice's length. -/
abbrev len (c : Call) : Nat := c.x.rest.length

/-- The model's run. -/
abbrev run (c : Call) : List Nat := firstRun c.g c.x.rest

end Call

/-- The function's outer memory: the runtime's, and the `S` bytes below the frame that `malloc`
uses. -/
def Out (c : Call) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ InRange (rspOf c.m0 - BitVec.ofNat 64 c.n) c.S a

/-- **The entry's facts**, from `NextPre`, by name. -/
structure Entry [Kraken.Labels] (c : Call) : Prop where
  stack : StackOk c.m0 c.n
  inv : c.rt.Inv c.σ c.m0.dmem
  liveApart : LiveApart c.σ
  scr : ∀ p, scratch c.m0 c.n p → ¬c.σ.own p
  got : GotAt c.m0 c.n (rwRegions c.m0 c.x ++ roRegions c.x) ["malloc"]
  iter : IterAt c.m0.dmem c.it c.x
  gp : UsizeAt c.m0.dmem c.x.gp c.g
  gp2 : UsizeAt c.m0.dmem c.x.gp2 c.g
  rp : UsizeAt c.m0.dmem c.x.rp (2 ^ c.g)
  np : UsizeAt c.m0.dmem c.x.np c.next
  g64 : c.g < 64
  outMap : Mapped c.m0.dmem c.out 48
  rw : Regions c.σ c.m0 c.n (rwRegions c.m0 c.x)
  ro : ∀ r ∈ roRegions c.x, OffStack c.m0 c.n r.1 r.2 ∧ ∀ i < r.2, ¬c.σ.own (off r.1 i)
  rwro : ∀ r ∈ rwRegions c.m0 c.x, ∀ q ∈ roRegions c.x, Apart r.1 r.2 q.1 q.2
  retGot : ∀ p, InRange (rspOf c.m0) 8 p ∨ InRange (gotAddr "malloc") 8 p → ¬c.σ.own p

theorem Entry.of [Kraken.Labels] {c : Call} (h : NextPre c.rt c.S c.σ c.x c.g c.next c.m0) :
    Entry c :=
  let ⟨⟨hs, hi, hl, hscr⟩, hgot, hit, hgp, hgp2, hrp, hnp, hg, hout, hrw, hro, hrwro, hrg⟩ := h
  ⟨hs, hi, hl, hscr, hgot, hit, hgp, hgp2, hrp, hnp, hg, hout, hrw, hro, hrwro, hrg⟩

/-! ## The model's run -/

/-- The first run of `q :: rest`: `q`, then the elements after it with its key. -/
theorem head_blockRuns (key : Nat → Nat) :
    ∀ (q : Nat) (rest : List Nat),
      (blockRuns key (q :: rest)).head? = some (q :: rest.takeWhile fun y => key y = key q)
  | q, [] => rfl
  | q, r :: rest => by
    have ih := head_blockRuns key r rest
    unfold blockRuns
    cases h : blockRuns key (r :: rest) with
    | nil => rw [h] at ih; cases ih
    | cons run runs =>
      rw [h] at ih
      simp only [List.head?_cons, Option.some.injEq] at ih
      subst ih
      simp only [runKey, List.head?_cons, Option.map_some, Option.getD_some]
      by_cases hk : key r = key q
      · simp [hk]
      · simp [hk]

/-- `takeWhile` stops at the first element that fails. -/
theorem takeWhile_eq_take {p : Nat → Bool} :
    ∀ (l : List Nat) (L : Nat), L ≤ l.length → (∀ j (h : j < l.length), j < L → p l[j] = true) →
      (∀ h : L < l.length, p l[L] = false) → l.takeWhile p = l.take L
  | [], L, _, _, _ => by simp
  | a :: l, 0, _, _, hend => by
    have := hend (by simp)
    simp only [List.getElem_cons_zero] at this
    simp [this]
  | a :: l, L + 1, hL, hall, hend => by
    have h0 := hall 0 (by simp) (by omega)
    simp only [List.getElem_cons_zero] at h0
    rw [List.takeWhile_cons, h0, List.take_succ_cons]
    simp only [ite_true]
    congr 1
    exact takeWhile_eq_take l L (by simpa using hL)
      (fun j hj hjL => by
        have := hall (j + 1) (by simpa using hj) (by omega)
        rwa [List.getElem_cons_succ] at this)
      fun h => by
        have := hend (by simpa using h)
        rwa [List.getElem_cons_succ] at this

/-- **The run the scan finds**: the first `L ≥ 1` elements share the first's key, and the slice
ends there or the next does not: they are `firstRun`. -/
theorem firstRun_eq {g : Nat} {rest : List Nat} {L : Nat} (h1 : 1 ≤ L) (hL : L ≤ rest.length)
    (hsame : ∀ j (h : j < L), rest[j]'(by omega) / 2 ^ g = rest[0]'(by omega) / 2 ^ g)
    (hend : ∀ h : L < rest.length, rest[L] / 2 ^ g ≠ rest[0]'(by omega) / 2 ^ g) :
    firstRun g rest = rest.take L := by
  match rest, L, h1, hL with
  | [], _, _, hL => simp at hL; omega
  | _ :: _, 0, h1, _ => omega
  | q :: rest, L + 1, _, hL =>
    unfold firstRun
    rw [head_blockRuns, Option.getD_some, List.take_succ_cons]
    congr 1
    simp only [List.length_cons] at hL
    exact takeWhile_eq_take rest L (by omega)
      (fun j hj hjL => by simpa using hsame (j + 1) (by omega))
      fun h => by
        have := hend (by simpa using h)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
        simpa using this

end

end ProverAsm.Ntt.X64.RebuildNext
