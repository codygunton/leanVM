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


/-! ## Regions -/

/-- The byte at offset `j < n` of `n` bytes is one of them. -/
theorem inRange_of_lt (b : BitVec 64) {j n : Nat} (h : j < n) : InRange b n (b + BitVec.ofNat 64 j) := by
  show (b + BitVec.ofNat 64 j - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) h

/-- A region the function may touch, as it was at the entry: not wrapping, data memory, none of
its bytes outer memory. -/
def Clean (c : Call) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped c.m0.dmem b n ∧ ∀ i < n, ¬Out c (b + BitVec.ofNat 64 i)

/-- The bytes the allocator may hand out: the runtime's, or not data memory at the entry. -/
def Heapish (c : Call) (a : BitVec 64) : Prop := c.σ.own a ∨ Unm c.m0 a

/-- **Apart by ownership**: bytes the allocator may hand out are none of a clean region's. -/
theorem apart_of_heapish {c : Call} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n, Heapish c (b + BitVec.ofNat 64 i)) (hc : Clean c b2 n2) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases h i hi with h | h
  · exact hc.2.2 j hj (by rw [← hj']; exact .inl h)
  · have h' : c.m0.dmem.get? (b + BitVec.ofNat 64 i) = none := Option.isNone_iff_eq_none.mp h
    have := hc.2.1 j hj
    rw [← hj', h'] at this
    exact absurd this (by decide)

/-- A sub-range of a region apart from another is apart from it. -/
theorem Apart.sub_left {a a' b : BitVec 64} {n n' m : Nat} (h : Apart a n b m)
    (h1 : a.toNat ≤ a'.toNat) (h2 : a'.toNat + n' ≤ a.toNat + n) : Apart a' n' b m := by
  unfold Apart at *
  omega

/-- A sub-range of a clean region is clean. -/
theorem Clean.sub {c : Call} {b : BitVec 64} {n o n' : Nat} (h : Clean c b n) (ho : o + n' ≤ n)
    (hn' : 0 < n') : Clean c (b + BitVec.ofNat 64 o) n' := by
  obtain ⟨hnw, hmap, hout⟩ := h
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [addr_add]; exact hmap _ (by omega)
  · rw [addr_add]; exact hout _ (by omega)

/-- The stack region of the call, with the return address. -/
abbrev Call.stk (c : Call) : BitVec 64 × Nat := (rspOf c.m0 - BitVec.ofNat 64 c.n, c.n + 8)

namespace Entry

variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

theorem rsp_toNat : c.n ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n ∧
    c.base.toNat = (rspOf c.m0).toNat - 80 := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hn : 80 ≤ c.n := by simp only [Call.n, nextStack]; omega
  have := (rspOf c.m0).isLt
  refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [Call.base, frameSize, BitVec.toNat_sub, BitVec.toNat_ofNat] <;>
    omega

/-- The frame is clean: the stack below RSP (none of the runtime's), the return address (none of
the runtime's either). -/
theorem frame_clean : Clean c c.base 88 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hn : 80 ≤ c.n := by simp only [Call.n, nextStack]; omega
  have hb : c.base = rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.n - 80) := by
    apply BitVec.eq_of_toNat_eq
    rw [h4, toNat_add_ofNat _ _ (by omega), h3]
    omega
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, fun i hi h => ?_⟩
  · rw [hb, addr_add]
    exact he.stack.2.2 _ (by omega)
  · have hiN : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases h with h | h
    · by_cases hi80 : i < 80
      · refine he.scr _ ?_ h
        unfold scratch
        rw [inRange_iff (by omega), hiN, h3]
        omega
      · refine he.retGot _ (.inl ?_) h
        rw [inRange_iff (by omega), hiN]
        omega
    · have hS : c.n = 80 + c.S := rfl
      rw [inRange_iff (by rw [h3]; omega), h3, hiN, h4] at h
      omega

/-- A region off the stack, none of the runtime's: clean, given it is data memory. -/
theorem clean_of_off {b : BitVec 64} {n : Nat} (ho : OffStack c.m0 c.n b n)
    (hno : ∀ i < n, ¬c.σ.own (off b i)) (hmap : Mapped c.m0.dmem b n) : Clean c b n := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  obtain ⟨hnw, hap⟩ := ho
  refine ⟨hnw, hmap, fun i hi h => ?_⟩
  rcases h with h | h
  · exact hno i hi h
  · have hS : c.n = 80 + c.S := rfl
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [h3] at hap
    rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega)] at h
    omega

/-- A region off the stack is apart from the frame. -/
theorem apart_frame {b : BitVec 64} {n : Nat} (ho : OffStack c.m0 c.n b n) : Apart b n c.base 88 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hS : c.n = 80 + c.S := rfl
  have hap := ho.2
  unfold Apart at hap ⊢
  rw [h3] at hap
  rw [h4]
  omega

/-- The written regions, by name: off the stack, none of the runtime's. -/
theorem rw_off : ∀ r ∈ rwRegions c.m0 c.x, OffStack c.m0 c.n r.1 r.2 ∧ ∀ i < r.2, ¬c.σ.own (off r.1 i) :=
  he.rw.1

theorem out_clean : Clean c c.out 48 :=
  he.clean_of_off (he.rw_off (c.out, 48) (by simp [rwRegions])).1
    (he.rw_off (c.out, 48) (by simp [rwRegions])).2 he.outMap

theorem it_mapped : Mapped c.m0.dmem c.it 48 := fun i hi => by
  obtain ⟨h0, h8, h16, h24, h32, h40, -⟩ := he.iter
  have e : ∀ j < 8, ∀ o, i = o + j → (c.m0.dmem.get? (c.it + BitVec.ofNat 64 i)).isSome =
      (c.m0.dmem.get? (off c.it o + BitVec.ofNat 64 j)).isSome := fun j _ o h => by
    rw [addr_add, h]
  by_cases a1 : i < 8
  · exact UsizeAt.mapped h0 i a1
  by_cases a2 : i < 16
  · rw [e (i - 8) (by omega) 8 (by omega)]; exact UsizeAt.mapped h8 _ (by omega)
  by_cases a3 : i < 24
  · rw [e (i - 16) (by omega) 16 (by omega)]; exact UsizeAt.mapped h16 _ (by omega)
  by_cases a4 : i < 32
  · rw [e (i - 24) (by omega) 24 (by omega)]; exact UsizeAt.mapped h24 _ (by omega)
  by_cases a5 : i < 40
  · rw [e (i - 32) (by omega) 32 (by omega)]; exact UsizeAt.mapped h32 _ (by omega)
  · rw [e (i - 40) (by omega) 40 (by omega)]; exact UsizeAt.mapped h40 _ (by omega)

theorem it_clean : Clean c c.it 48 :=
  he.clean_of_off (he.rw_off (c.it, 48) (by simp [rwRegions])).1
    (he.rw_off (c.it, 48) (by simp [rwRegions])).2 he.it_mapped

theorem np_clean : Clean c c.x.np 8 :=
  he.clean_of_off (he.rw_off (c.x.np, 8) (by simp [rwRegions])).1
    (he.rw_off (c.x.np, 8) (by simp [rwRegions])).2
    (UsizeAt.mapped he.np)

theorem rp_clean : Clean c c.x.rp 8 :=
  he.clean_of_off (he.ro (c.x.rp, 8) (by simp [roRegions])).1
    (he.ro (c.x.rp, 8) (by simp [roRegions])).2
    (UsizeAt.mapped he.rp)

theorem gp_clean : Clean c c.x.gp 8 :=
  he.clean_of_off (he.ro (c.x.gp, 8) (by simp [roRegions])).1
    (he.ro (c.x.gp, 8) (by simp [roRegions])).2
    (UsizeAt.mapped he.gp)

theorem gp2_clean : Clean c c.x.gp2 8 :=
  he.clean_of_off (he.ro (c.x.gp2, 8) (by simp [roRegions])).1
    (he.ro (c.x.gp2, 8) (by simp [roRegions])).2
    (UsizeAt.mapped he.gp2)

theorem slice_mapped : Mapped c.m0.dmem c.x.ptr (8 * c.len) := fun i hi => by
  have := UsizeAt.mapped (he.iter.2.2.2.2.2.2 (i / 8) (by simp only [Call.len] at hi; omega)) (i % 8)
    (Nat.mod_lt _ (by decide))
  rwa [addr_add, Nat.div_add_mod] at this

theorem slice_clean : Clean c c.x.ptr (8 * c.len) :=
  he.clean_of_off (he.ro (c.x.ptr, (8 * c.len)) (by simp [roRegions])).1
    (he.ro (c.x.ptr, (8 * c.len)) (by simp [roRegions])).2 he.slice_mapped

theorem got_clean : Clean c (gotAddr "malloc") 8 := by
  obtain ⟨hb, hnw, hap, -⟩ := he.got.1 "malloc" (by simp)
  refine he.clean_of_off ⟨hnw, hap⟩ (fun i hi h => he.retGot _ (.inr (inRange_of_lt _ hi)) h)
    fun i hi => ?_
  rw [hb i (by simpa only [Int.toBytes_length] using hi)]
  rfl

theorem got_apart : ∀ r ∈ rwRegions c.m0 c.x ++ roRegions c.x, Apart (gotAddr "malloc") 8 r.1 r.2 :=
  (he.got.1 "malloc" (by simp)).2.2.2

theorem got_apart_frame : Apart (gotAddr "malloc") 8 c.base 88 :=
  he.apart_frame ⟨(he.got.1 "malloc" (by simp)).2.1, (he.got.1 "malloc" (by simp)).2.2.1⟩

end Entry

end

end ProverAsm.Ntt.X64.RebuildNext
