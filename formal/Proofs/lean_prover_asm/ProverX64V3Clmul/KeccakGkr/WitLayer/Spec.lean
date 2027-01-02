module

import ProverX64V3Clmul.Runtime.DfRun
public import ProverX64V3Clmul.KeccakGkr.WitLayer.Exec
public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc

/-!
# `Witness::layer` meets its contract (x86-64)

**`layer_spec`**: on a witness laid out as `WitAt` says, `Witness::layer` meets `Skip.LayerSpec`
with the witness's invariant `WitAt`, its bytes `WitFp` and its blocks `blocksOf`, for any bound on
`g`. **`layer_has`**: it does not stop on a block that exists (`HasBlock`), as each written block of a full witness does (`WitV.Full.has`).
**`layer_hasR`**: the same under any step relation that takes the steps within the witness's bytes and the call's stack (`In`), as in a claim of the pool.

The witness (`WitV`): its extents, each a run of `count` blocks from block `first` whose data holds
`dat` (`Ext`), in a buffer of 40-byte headers; the padding extent, if any; `written`. `layer(round,
g)` takes the first extent that ends after `g` when `g < written`, else the padding, and returns the
block at word `(g + count·round − first)·12800` of its data, in wrapping arithmetic, when the data
holds its `12800` words; else it panics. `blocksOf` is that block.

The run: the entry (`wEntry`) pushes a word and branches on `written`; the search visits the extents
in order (`search_step`, an induction on the extents left: `test_step` by `wTest`, then the
extent's load by `wLoad`); the found extent (`found_step`, `wFound`) and the padding (`pad_step`,
`wPad`) check the bounds and return (`ret_at`); each panic is a stop call (`stop_at`).
-/

namespace ProverX64V3Clmul.KeccakGkr.WitLayer

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.WitnessLayer
open NativeRustcX64.Sym.Cfg (stopS stop_callAcc)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift walk_dfR)

@[expose] public section

/-- An extent: `count` blocks from block `first`, its data's `len` words `dat` at `ptr`. -/
structure Ext where
  ptr : BitVec 64
  len : Nat
  first : Nat
  count : Nat
  dat : Nat → BitVec 64

/-- A witness as `layer` reads it: its extents, their headers' buffer, the padding, `written`. -/
structure WitV where
  exts : List Ext
  extsPtr : BitVec 64
  pad : Option Ext
  written : Nat

/-- The block's word offset in an extent, `(g + count·round − first)·12800`, wrapping. -/
def offOf (e : Ext) (r g : Nat) : BitVec 64 :=
  (BitVec.ofNat 64 g + BitVec.ofNat 64 e.count * BitVec.ofNat 64 r - BitVec.ofNat 64 e.first) *
    BitVec.ofNat 64 12800

/-- The padding's block offset, `round·count·12800`, wrapping. -/
def padOff (e : Ext) (r : Nat) : BitVec 64 :=
  BitVec.ofNat 64 r * BitVec.ofNat 64 e.count * BitVec.ofNat 64 12800

/-- The extent that holds block `g`: the first that ends after it. -/
def WitV.extOf (V : WitV) (g : Nat) : Option Ext := V.exts.find? fun e ↦ decide (g < e.first + e.count)

/-- **The block `layer(round, g)` returns**, word `i`. -/
def blocksOf (V : WitV) (r g i : Nat) : BitVec 64 :=
  if g < V.written then
    match V.extOf g with
    | some e => e.dat ((offOf e r g).toNat + i)
    | none => 0
  else
    match V.pad with
    | some e => e.dat ((padOff e r).toNat + i)
    | none => 0

/-- **The block `layer(round, g)` asks for exists**: the first extent that ends after `g`, or the padding for `g ≥ written`, has the block's `12800` words. -/
def HasBlock (V : WitV) (r g : Nat) : Prop :=
  ∃ (e : Ext) (off : BitVec 64), (if g < V.written then V.extOf g = some e ∧ off = offOf e r g else V.pad = some e ∧ off = padOff e r) ∧ off.toNat + Skip.blockWords ≤ e.len

/-- **A witness whose written blocks are all there**: each extent holds `rounds` rounds of its blocks; the extents are in the blocks' order, and
each written block is in one. -/
structure WitV.Full (V : WitV) (rounds : Nat) : Prop where
  len : ∀ e ∈ V.exts, e.len = rounds * e.count * Skip.blockWords ∧ e.len < 2 ^ 61
  sorted : V.exts.Pairwise fun a b ↦ a.first + a.count ≤ b.first
  cover : ∀ g < V.written, ∃ e ∈ V.exts, e.first ≤ g ∧ g < e.first + e.count

/-- An extent's data: its words, not wrapping around, `first + count` without overflow. -/
def ExtOk (d : DataMem) (e : Ext) : Prop :=
  e.first + e.count < 2 ^ 64 ∧ e.len < 2 ^ 61 ∧ NoWrap e.ptr (8 * e.len) ∧
    ∀ j < e.len, WordAt d (e.ptr + BitVec.ofNat 64 (8 * j)) 8 (e.dat j).toNat

/-- An extent's header at `h`: the data's buffer at `8`, its length at `16`, `first`, `count`. -/
def ExtHdr (d : DataMem) (h : BitVec 64) (e : Ext) : Prop :=
  KeccakF.WordAt d (h + BitVec.ofNat 64 8) e.ptr ∧
    KeccakF.WordAt d (h + BitVec.ofNat 64 16) (BitVec.ofNat 64 e.len) ∧
    KeccakF.WordAt d (h + BitVec.ofNat 64 24) (BitVec.ofNat 64 e.first) ∧
    KeccakF.WordAt d (h + BitVec.ofNat 64 32) (BitVec.ofNat 64 e.count)

/-- The `None` of the padding: its data's capacity `-1`. -/
abbrev noneCap : BitVec 64 := BitVec.ofNat 64 18446744073709551615

/-- **The witness at `w`**: the extents' headers at `8`, their count at `16`, each `ExtHdr` and
`ExtOk`; the padding at `24` (`None` the capacity `-1`), `ExtOk`; `written` at `80`. -/
def WitAt (w : BitVec 64) (V : WitV) (d : DataMem) : Prop :=
  Mapped d w 88 ∧ NoWrap w 88 ∧
    KeccakF.WordAt d (w + BitVec.ofNat 64 8) V.extsPtr ∧
    KeccakF.WordAt d (w + BitVec.ofNat 64 16) (BitVec.ofNat 64 V.exts.length) ∧
    KeccakF.WordAt d (w + BitVec.ofNat 64 80) (BitVec.ofNat 64 V.written) ∧
    V.written < 2 ^ 64 ∧ 40 * V.exts.length < 2 ^ 64 ∧ NoWrap V.extsPtr (40 * V.exts.length) ∧
    Mapped d V.extsPtr (40 * V.exts.length) ∧
    (∀ i (hi : i < V.exts.length),
      ExtHdr d (V.extsPtr + BitVec.ofNat 64 (40 * i)) V.exts[i] ∧ ExtOk d V.exts[i]) ∧
    match V.pad with
    | none => KeccakF.WordAt d (w + BitVec.ofNat 64 24) noneCap
    | some e => (∃ c, c ≠ noneCap ∧ KeccakF.WordAt d (w + BitVec.ofNat 64 24) c) ∧
        ExtHdr d (w + BitVec.ofNat 64 24) e ∧ ExtOk d e

/-- **The witness's bytes**: its 88 bytes, the extents' headers, the extents' and the padding's
data. -/
def WitFp (w : BitVec 64) (V : WitV) (p : BitVec 64) : Prop :=
  InRange w 88 p ∨ InRange V.extsPtr (40 * V.exts.length) p ∨
    ∃ e ∈ V.exts ++ V.pad.toList, InRange e.ptr (8 * e.len) p

/-- **What a call entered at `m0` may touch**, under the step relation `tr`: `tr` takes every step that reads only `Rd` and writes only `Wr`, the
witness's bytes are in `Rd`, and the call's `S` bytes of stack are in both. -/
structure In [Host] (tr : MachineState → (MachineState → Prop) → Prop) (Rd Wr : BitVec 64 → Prop) (S : Nat) (w : BitVec 64) (V : WitV)
    (m0 : MachineData) : Prop where
  lift : Lift tr Rd Wr
  wit : ∀ q, WitFp w V q → Rd q
  stk : ∀ q, scratchRet m0 S q → Rd q ∧ Wr q

/-- The environment of a walk of the function: its frame, and the regions `rest`, those of `ro` read-only. -/
abbrev fEnv (m0 m : MachineData) (rest : List (BitVec 64 × Nat)) (ro : List Nat) : Env :=
  { Calib.frameEnv m0 m 8 rest with roRegions := ro }

end

public section

/-! ## The witness's bytes -/

theorem inRange_add' {a : BitVec 64} {n i : Nat} (hnw : a.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  rw [NativeRustcX64.Sym.inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A word inside a range keeps its value where memory agrees on the range. -/
theorem kword_of_agree {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {v : BitVec 64}
    (h : KeccakF.WordAt d a v) (hR : ∀ i < 8, R (a + BitVec.ofNat 64 i))
    (hs : ∀ p, R p → d'.get? p = d.get? p) : KeccakF.WordAt d' a v :=
  Runtime.BytesAt.of_same h fun j hj ↦ hs _ (hR j (by simpa using hj))

theorem mapped_of_agree {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {n : Nat}
    (h : Mapped d a n) (hR : ∀ i < n, R (a + BitVec.ofNat 64 i))
    (hs : ∀ p, R p → d'.get? p = d.get? p) : Mapped d' a n :=
  fun i hi ↦ by rw [hs _ (hR i hi)]; exact h i hi

theorem extOk_of_agree {d d' : DataMem} {R : BitVec 64 → Prop} {e : Ext} (h : ExtOk d e)
    (hR : ∀ i < 8 * e.len, R (e.ptr + BitVec.ofNat 64 i))
    (hs : ∀ p, R p → d'.get? p = d.get? p) : ExtOk d' e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun j hj ↦ WordAt.of_agree (h4 j hj) fun t ht ↦ hs _ ?_⟩
  rw [addr_add]
  exact hR _ (by omega)

/-- `WitAt` reads only `WitFp`. -/
theorem witFrame (w : BitVec 64) (V : WitV) : Skip.WitFrame (WitAt w V) (WitFp w V) := by
  intro d d' h hs
  obtain ⟨hm, hnw, h8, h16, h80, hwr, hn, hxnw, hxm, hx, hpad⟩ := h
  have hw : ∀ i < 88, WitFp w V (w + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (inRange_add' hnw hi)
  have hwo : ∀ o, o + 8 ≤ 88 → ∀ i < 8, WitFp w V (w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi ↦ by rw [addr_add]; exact hw _ (by omega)
  have hext : ∀ e ∈ V.exts ++ V.pad.toList, NoWrap e.ptr (8 * e.len) → ∀ i < 8 * e.len,
      WitFp w V (e.ptr + BitVec.ofNat 64 i) := fun e he hnwe i hi ↦
    .inr (.inr ⟨e, he, inRange_add' hnwe hi⟩)
  refine ⟨mapped_of_agree hm hw hs, hnw, kword_of_agree h8 (hwo 8 (by omega)) hs,
    kword_of_agree h16 (hwo 16 (by omega)) hs, kword_of_agree h80 (hwo 80 (by omega)) hs, hwr, hn, hxnw,
    mapped_of_agree hxm (fun i hi ↦ .inr (.inl (inRange_add' hxnw hi))) hs, fun i hi ↦ ?_, ?_⟩
  · obtain ⟨⟨e8, e16, e24, e32⟩, hok⟩ := hx i hi
    have hh : ∀ o, o + 8 ≤ 40 → ∀ t < 8,
        WitFp w V (V.extsPtr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 o + BitVec.ofNat 64 t) :=
      fun o ho t ht ↦ by
        rw [addr_add, addr_add]
        exact .inr (.inl (inRange_add' hxnw (by omega)))
    exact ⟨⟨kword_of_agree e8 (hh 8 (by omega)) hs, kword_of_agree e16 (hh 16 (by omega)) hs,
      kword_of_agree e24 (hh 24 (by omega)) hs, kword_of_agree e32 (hh 32 (by omega)) hs⟩,
      extOk_of_agree hok (hext _ (List.mem_append_left _ (List.getElem_mem hi)) hok.2.2.1) hs⟩
  · revert hpad hext
    cases V.pad with
    | none => intro hpad _; exact kword_of_agree hpad (hwo 24 (by omega)) hs
    | some e =>
      intro ⟨⟨c, hc, hcw⟩, ⟨e8, e16, e24, e32⟩, hok⟩ hext
      have hh : ∀ o, o + 8 ≤ 40 → ∀ t < 8,
          WitFp w V (w + BitVec.ofNat 64 24 + BitVec.ofNat 64 o + BitVec.ofNat 64 t) :=
        fun o ho t ht ↦ by rw [addr_add, addr_add]; exact hw _ (by omega)
      exact ⟨⟨c, hc, kword_of_agree hcw (hwo 24 (by omega)) hs⟩,
        ⟨kword_of_agree e8 (hh 8 (by omega)) hs, kword_of_agree e16 (hh 16 (by omega)) hs,
          kword_of_agree e24 (hh 24 (by omega)) hs, kword_of_agree e32 (hh 32 (by omega)) hs⟩,
        extOk_of_agree hok (hext e (by simp) hok.2.2.1) hs⟩

/-! ## The block returned -/

/-- **The block at word `off` of an extent's data** that holds its `12800` words: its words are
`dat` from `off`, it does not wrap, and its bytes are the data's. -/
theorem block_at {d : DataMem} {e : Ext} (he : ExtOk d e) {off : BitVec 64}
    (hoff : off.toNat + Skip.blockWords ≤ e.len) :
    let b := e.ptr + (off <<< 3)
    (∀ i < Skip.blockWords, WordAt d (b + BitVec.ofNat 64 (8 * i)) 8 (e.dat (off.toNat + i)).toNat) ∧
      NoWrap b (8 * Skip.blockWords) ∧
      ∀ i < 8 * Skip.blockWords, InRange e.ptr (8 * e.len) (b + BitVec.ofNat 64 i) := by
  obtain ⟨-, hlen, hnw, hw⟩ := he
  unfold NoWrap at hnw
  unfold Skip.blockWords at hoff ⊢
  have hsh : off <<< 3 = BitVec.ofNat 64 (8 * off.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hb : (e.ptr + (off <<< 3)).toNat = e.ptr.toNat + 8 * off.toNat := by
    rw [hsh, toNat_add_ofNat _ _ (by omega)]
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [hsh, addr_add, show 8 * off.toNat + 8 * i = 8 * (off.toNat + i) by ring]
    exact hw _ (by omega)
  · unfold NoWrap
    rw [hb]
    omega
  · rw [NativeRustcX64.Sym.inRange_iff hnw, toNat_add_ofNat _ _ (by omega), hb]
    omega

/-- The extent that holds `g` is the first that ends after it. -/
theorem extOf_eq {V : WitV} {g i : Nat} (hi : i < V.exts.length)
    (hlt : g < V.exts[i].first + V.exts[i].count)
    (hpre : ∀ j (hj : j < i), ¬ g < (V.exts[j]'(by omega)).first + (V.exts[j]'(by omega)).count) :
    V.extOf g = some V.exts[i] := by
  unfold WitV.extOf
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using hlt, i, hi, rfl, fun j hj ↦ ?_⟩
  simpa using hpre j hj

/-! ## The frame -/

section Frame

variable {m0 m : MachineData} {S : Nat}

/-- The frame's bytes, the `8` below the entry's RSP and the return address, are the call's. -/
theorem frame_scratch (hst : StackOk m0 S) (hS : 16 ≤ S) {i : Nat} (hi : i < 16) :
    scratchRet m0 S (stackBelow m0 8 + BitVec.ofNat 64 i) := by
  have := hst.1
  have := hst.2.1
  rw [KeccakGkr.scratchRet_iff hst.1 hst.2.1, toNat_add_ofNat _ _ (by
    rw [Calib.stackBelow_toNat (by omega)]; omega), Calib.stackBelow_toNat (by omega)]
  omega

theorem frame_mapped (hst : StackOk m0 S) (hS : 16 ≤ S) (hk : Kept m0.dmem m.dmem) :
    Mapped m.dmem (stackBelow m0 8) 16 := fun i hi ↦ by
  refine hk _ ?_
  have := hst.2.2 (S - 8 + i) (by omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 8 + i) =
      stackBelow m0 8 + BitVec.ofNat 64 i by
    unfold stackBelow
    have := hst.1
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; have := hst.2.1; omega),
      toNat_add_ofNat _ _ (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; have := hst.2.1; omega),
      KeccakGkr.toNat_sub_of_le (by omega), KeccakGkr.toNat_sub_of_le (by omega)]
    omega] at this

/-- The environment of a walk: the frame, and the region `(a, n)` of the witness's bytes. -/
theorem fenv_wf (hst : StackOk m0 S) (hS : 16 ≤ S) (hk : Kept m0.dmem m.dmem) {a : BitVec 64}
    {n : Nat} (hn : 0 < n) (hnw : NoWrap a n) (hm : Mapped m.dmem a n)
    (hap : ∀ i < n, ¬ scratchRet m0 S (a + BitVec.ofNat 64 i)) :
    (fEnv m0 m [(a, n)] [1]).WFRo := by
  have hfnw : NoWrap (stackBelow m0 8) 16 :=
    Calib.frame_noWrap (ProverX64V3Clmul.Runtime.StackOk.mono hst (by omega))
  suffices h : (Calib.frameEnv m0 m 8 [(a, n)]).WF from
    ⟨h.noWrap, h.mapped, fun r r' b b' n n' _ hne ↦ h.disjoint r r' b b' n n' hne⟩
  refine Env.wf_of ⟨⟨frame_mapped hst hS hk, hfnw⟩, ⟨hm, hnw⟩, trivial⟩
    (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  rw [List.mem_singleton] at he
  subst he
  exact ProverAsm.Runtime.LibcWitness.apart_of_disjoint hfnw hnw hn fun i hi j hj he ↦
    hap j hj (he ▸ frame_scratch hst hS (by omega))

theorem fenv_wf0 (hst : StackOk m0 S) (hS : 16 ≤ S) (hk : Kept m0.dmem m.dmem) :
    (fEnv m0 m [] []).WFRo :=
  (Env.wf_of (env := Calib.frameEnv m0 m 8 []) ⟨⟨frame_mapped hst hS hk,
    Calib.frame_noWrap (ProverX64V3Clmul.Runtime.StackOk.mono hst (by omega))⟩, trivial⟩
    (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)).toWFRo

/-- A walk's regions are within what the call may touch. -/
theorem fenv_in [Host] {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop} {w : BitVec 64} {V : WitV}
    (A : In tr Rd Wr S w V m0) (hst : StackOk m0 S) (hS : 16 ≤ S) {rest : List (BitVec 64 × Nat)} {ro : List Nat}
    (hr : ∀ r ∈ rest, ∀ i < r.2, WitFp w V (r.1 + BitVec.ofNat 64 i)) (hro : ∀ j < rest.length, j + 1 ∈ ro) :
    ProverAsm.Runtime.EnvIn Rd Wr (fEnv m0 m rest ro) := by
  intro r b n hb i hi
  cases r with
  | zero => cases hb; exact ⟨(A.stk _ (frame_scratch hst hS hi)).1, fun _ ↦ (A.stk _ (frame_scratch hst hS hi)).2⟩
  | succ r =>
    have hb : rest[r]? = some (b, n) := hb
    exact ⟨A.wit _ (hr _ (List.mem_of_getElem? hb) i hi), fun h ↦ absurd (hro r (List.getElem?_eq_some_iff.mp hb).1) h⟩

end Frame

/-! ## The run -/

variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- The goal of a run from `m0`: back at the caller with `layer`'s postcondition, or at a stop, which a run reaches only if the block does not exist. -/
abbrev Goal (S : Nat) (w : BitVec 64) (V : WitV) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (∀ i < Skip.blockWords, WordAt st.data.dmem (reg st.data .rax + BitVec.ofNat 64 (8 * i)) 8
      (blocksOf V (reg m0 .rsi).toNat (reg m0 .rdx).toNat i).toNat) ∧
    NoWrap (reg st.data .rax) (8 * Skip.blockWords) ∧
    (∀ i < 8 * Skip.blockWords, WitFp w V (reg st.data .rax + BitVec.ofNat 64 i)) ∧
    NoEffectPost S m0 st.data ∧ st.data.df = false) ∨ (AtStop st ∧ ¬ HasBlock V (reg m0 .rsi).toNat (reg m0 .rdx).toNat)

/-- **After the entry's push**, memory `d1`: RSP 8 below the entry's, the direction flag clear, RSI,
RDX and the callee-saved registers the entry's. -/
structure Cur (m0 : MachineData) (d1 : DataMem) (st : MachineState) : Prop where
  rsp : rspOf st.data = stackBelow m0 8
  mem : st.data.dmem = d1
  df : st.data.df = false
  rsi : reg st.data .rsi = reg m0 .rsi
  rdx : reg st.data .rdx = reg m0 .rdx
  saved : ∀ r ∈ savedRegs, reg st.data r = reg m0 r

/-- **The facts of the call**, after the push: memory `d1` the entry's but for the pushed word, the
witness in it, its bytes off the call's stack. -/
structure Call (S : Nat) (w : BitVec 64) (V : WitV) (m0 : MachineData) (d1 : DataMem) : Prop where
  hS : 16 ≤ S
  stack : StackOk m0 S
  same : SameOutside m0.dmem d1 (InRange (stackBelow m0 8) 8)
  kept : Kept m0.dmem d1
  wit : WitAt w V d1
  apart : ∀ p, scratchRet m0 S p → ¬ WitFp w V p

theorem stop_at (hp : Placed code k) {S : Nat} {w : BitVec 64} {V : WitV} {m0 : MachineData} (A : In tr Rd Wr S w V m0)
    {d1 : DataMem} (C : Call S w V m0 d1) {st : MachineState} (hrsp : rspOf st.data = stackBelow m0 8)
    (hmem : st.data.dmem = d1) {d : Nat} (hd : d = 49 ∨ d = 54 ∨ d = 59 ∨ d = 64)
    (hpc : st.pc = Host.addrOf (k + d)) (hno : ¬ HasBlock V (reg m0 .rsi).toNat (reg m0 .rdx).toNat) :
    Eventually tr (Goal S w V m0) st := by
  have hst := C.stack
  have hS := C.hS
  have hT := hst.1
  have hF : (stackBelow m0 8).toNat = (rspOf m0).toNat - 8 := Calib.stackBelow_toNat (by omega)
  have h8 : 8 ≤ (rspOf st.data).toNat := by rw [hrsp, hF]; omega
  have hsc : ∀ i < 8, scratchRet m0 S (rspOf st.data - 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := hst.2.1
    have e : (rspOf st.data - 8#64).toNat = (rspOf m0).toNat - 16 := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, KeccakGkr.toNat_sub_of_le h8, hrsp, hF]
      omega
    rw [KeccakGkr.scratchRet_iff hst.1 hst.2.1, toNat_add_ofNat _ _ (by rw [e]; omega), e]
    omega
  -- The callee's return address goes to the 8 bytes below RSP, the call's stack.
  have hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8 := fun i hi ↦ by
    rw [hmem]
    refine C.kept _ ?_
    have := hst.2.2 (S - 16 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 16 + i) =
        rspOf st.data - 8#64 + BitVec.ofNat 64 i by
      rw [hrsp]
      unfold stackBelow
      apply BitVec.eq_of_toNat_eq
      have := hst.2.1
      have e1 := KeccakGkr.toNat_sub_of_le (r := rspOf m0) (S := S) (by omega)
      have e2 := KeccakGkr.toNat_sub_of_le (r := rspOf m0) (S := 8) (by omega)
      have e3 : (rspOf m0 - BitVec.ofNat 64 8 - 8#64).toNat = (rspOf m0).toNat - 16 := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          KeccakGkr.toNat_sub_of_le (by rw [e2]; omega), e2]
        omega
      rw [toNat_add_ofNat _ _ (by rw [e1]; omega), toNat_add_ofNat _ _ (by rw [e3]; omega), e1, e3]
      omega] at this
  have hcall : ∀ {lv : List Leaf}, (∀ lf ∈ lv, ∃ l ∈ stopEntries, ∃ d', lf.stop = .call l d') →
      lv.length = 1 → run code (jumpTable code) [] d stopS = some lv →
      Eventually tr (Goal S w V m0) st := by
    intro lv hl h1 hw
    match lv, h1 with
    | [lf], _ =>
      obtain ⟨l, hle, d', hs⟩ := hl lf (List.mem_singleton_self _)
      exact ((stop_callAcc hp hw (d' := d') (fun lf' hlf' ↦ by
        rw [List.mem_singleton] at hlf'; subst hlf'; exact ⟨l, hle, hs⟩) hpc h8 hmap (fun i hi ↦ (A.stk _ (hsc i hi)).1)
        fun i hi ↦ (A.stk _ (hsc i hi)).2).thenR A.lift fun _ h ↦ .done _ (.inr ⟨h, hno⟩)
  rcases hd with rfl | rfl | rfl | rfl
  · exact hcall (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], _, rfl⟩)
      rfl wStop49
  · exact hcall (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], _, rfl⟩)
      rfl wStop54
  · exact hcall (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], _, rfl⟩)
      rfl wStop59
  · exact hcall (fun lf hlf ↦ by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], _, rfl⟩)
      rfl wStop64

theorem ret_at {S : Nat} {w : BitVec 64} {V : WitV} {m0 : MachineData} {d1 : DataMem}
    (C : Call S w V m0 d1) {e : Ext} (he : e ∈ V.exts ++ V.pad.toList) {off : BitVec 64}
    (hoff : off.toNat + Skip.blockWords ≤ e.len)
    (hblk : ∀ i, blocksOf V (reg m0 .rsi).toNat (reg m0 .rdx).toNat i = e.dat (off.toNat + i))
    {st : MachineState} (hpc : st.pc = retOf m0) (hrsp : rspOf st.data = rspOf m0 + 8#64)
    (hmem : st.data.dmem = d1) (hdf : st.data.df = false)
    (hsv : ∀ r ∈ savedRegs, reg st.data r = reg m0 r) (hrax : reg st.data .rax = e.ptr + (off <<< 3)) :
    Goal S w V m0 st := by
  have hok : ExtOk d1 e := by
    have hw := C.wit.2.2.2.2.2.2.2.2.2
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact (hw.1 i hi).2
    · revert hw
      cases hpad : V.pad with
      | none => simp [hpad] at he
      | some e' =>
        simp only [hpad, Option.toList_some, List.mem_singleton] at he
        subst he
        exact fun h ↦ h.2.2.2
  obtain ⟨hwords, hnw, hin⟩ := block_at hok hoff
  refine .inl ⟨hpc, hrsp, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ⟨fun p hp ↦ ?_, fun r hr ↦ ?_, ?_⟩, hdf⟩
  · rw [hrax, hmem, hblk]
    exact hwords i hi
  · rw [hrax]; exact hnw
  · rw [hrax]
    exact .inr (.inr ⟨e, he, hin i hi⟩)
  · -- Memory: the pushed word is the call's scratch.
    rw [hmem]
    refine C.same p fun h ↦ hp ?_
    have hst := C.stack
    have hS := C.hS
    have := hst.1
    have := hst.2.1
    have hF : (stackBelow m0 8).toNat = (rspOf m0).toNat - 8 := Calib.stackBelow_toNat (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hF]; omega), hF] at h
    rw [KeccakGkr.scratch_iff (by omega)]
    omega
  · rcases (show r ∈ savedRegs by cases r <;> simp_all [calleeSaved, savedRegs]) with hr'
    exact hsv r hr'
  · rw [hmem]; exact C.kept

/-- RSP at the frame's start, in a walk's state. -/
theorem rsp_ptr0 {m0 m m' : MachineData} {rest : List (BitVec 64 × Nat)} {ro : List Nat} {S : SState}
    (hm : Match (fEnv m0 m rest ro) S m') (h : S.reg .rsp = some (.ptr 0 0)) :
    rspOf m' = stackBelow m0 8 := by
  show m'.regs.get64 .rsp = _
  rw [hm.regs .rsp _ h]
  show stackBelow m0 8 + BitVec.ofInt 64 0 = _
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- Memory after a walk without writes. -/
theorem mem_nil {m0 m m' : MachineData} {rest : List (BitVec 64 × Nat)} {ro : List Nat} {S : SState}
    (hm : Match (fEnv m0 m rest ro) S m') (hwf : (fEnv m0 m rest ro).WFRo)
    (h : S.mem = []) : m'.dmem = m.dmem :=
  hm.dmem_eq_ro hwf h

/-- The return address and RSP at a walk's `ret` from the frame's offset `8`. -/
theorem ret_frame {S : Nat} {w : BitVec 64} {V : WitV} {m0 : MachineData} {d1 : DataMem}
    (C : Call S w V m0 d1) {m m' : MachineData} {rest : List (BitVec 64 × Nat)} {ro : List Nat} {Sx : SState}
    (hd : m.dmem = d1) (hm : Match (fEnv m0 m rest ro) Sx m')
    (hsp : Sx.reg .rsp = some (.ptr 0 16)) {pc : Int64}
    (hpc : pc = Int64.ofBitVec ((Sym.load 0 8 8).eval (fEnv m0 m rest ro))) :
    pc = retOf m0 ∧ rspOf m' = rspOf m0 + 8#64 := by
  have hst8 : StackOk m0 8 := ProverX64V3Clmul.Runtime.StackOk.mono C.stack (by have := C.hS; omega)
  refine ⟨hpc.trans (Calib.load_ret hst8 fun j hj ↦ ?_), ?_⟩
  · rw [hd]
    refine C.same _ fun h ↦ ?_
    have := hst8.1
    have := hst8.2.1
    have hF : (stackBelow m0 8).toNat = (rspOf m0).toNat - 8 := Calib.stackBelow_toNat (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hF]; omega), hF,
      toNat_add_ofNat _ _ (by omega)] at h
    omega
  · show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]
    exact Calib.frame_rsp (m := m) (rest := rest) 8 8

omit [Host] in
/-- The bounds checks passed: the block's `12800` words in the data. -/
theorem bounds_ok {len off : BitVec 64} (h1 : ¬ len < off)
    (h2 : ¬ (len - off < BitVec.ofNat 64 12799 ∨ len - off = BitVec.ofNat 64 12799)) :
    off.toNat + Skip.blockWords ≤ len.toNat := by
  unfold Skip.blockWords
  rw [BitVec.lt_def] at h1
  have h3 : (len - off).toNat = len.toNat - off.toNat := by
    rw [BitVec.toNat_sub]; have := off.isLt; omega
  rw [BitVec.lt_def, h3] at h2
  have : (len - off).toNat ≠ 12799 := fun e ↦ h2 (.inr (BitVec.eq_of_toNat_eq e))
  rw [h3] at this
  simp only [BitVec.toNat_ofNat] at h2
  omega

omit [Host] in
/-- A block inside the data passes both checks. -/
theorem conds_of_bounds {len off : BitVec 64} (h : off.toNat + Skip.blockWords ≤ len.toNat) :
    ((len - off).ult (BitVec.ofNat 64 12799) || (len - off == BitVec.ofNat 64 12799)) = false ∧ len.ult off = false := by
  unfold Skip.blockWords at h
  have h3 : (len - off).toNat = len.toNat - off.toNat := by
    rw [BitVec.toNat_sub]; have := off.isLt; omega
  refine ⟨Bool.or_eq_false_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [BitVec.ult, h3, BitVec.toNat_ofNat]; simp; omega
  · rw [beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    rw [h3, BitVec.toNat_ofNat] at this
    omega
  · rw [BitVec.ult]; simp; omega

omit [Host] in
/-- The bounds checks as the walks' conditions have them. -/
theorem bounds_of_conds {len off : BitVec 64}
    (h : ((len - off).ult (BitVec.ofNat 64 12799) || (len - off == BitVec.ofNat 64 12799)) = false ∧
      len.ult off = false) :
    off.toNat + Skip.blockWords ≤ len.toNat := by
  obtain ⟨h1, h2⟩ := h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1
  refine bounds_ok (fun h ↦ ?_) fun h ↦ ?_
  · rw [← BitVec.ult_iff_lt] at h; rw [h] at h2; cases h2
  · rcases h with h | h
    · rw [← BitVec.ult_iff_lt] at h; rw [h] at h1; cases h1.1
    · exact h1.2 h

/-- A region of the witness's bytes in the walks' environment. -/
theorem wit_region {S : Nat} {w : BitVec 64} {V : WitV} {m0 : MachineData} {d1 : DataMem} (A : In tr Rd Wr S w V m0)
    (C : Call S w V m0 d1) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (hm : Mapped d1 a n)
    (hfp : ∀ i < n, WitFp w V (a + BitVec.ofNat 64 i)) {m : MachineData} (hd : m.dmem = d1)
    (hn : 0 < n) : (fEnv m0 m [(a, n)] [1]).WFRo ∧ ProverAsm.Runtime.EnvIn Rd Wr (fEnv m0 m [(a, n)] [1]) :=
  ⟨fenv_wf C.stack C.hS (hd ▸ C.kept) hn hnw (hd ▸ hm) fun i hi h ↦ C.apart _ h (hfp i hi),
    fenv_in A C.stack C.hS (fun r hr ↦ by rw [List.mem_singleton] at hr; subst hr; exact hfp)
      fun j hj ↦ by rw [show j = 0 from Nat.lt_one_iff.mp hj]; exact List.mem_singleton_self _⟩

/-- **The found extent `i`** (directive 20): the block's bounds checked, then its address returned. -/
theorem found_step (hp : Placed code k) {S : Nat} {w : BitVec 64} {V : WitV}
    {m0 : MachineData} (A : In tr Rd Wr S w V m0) {d1 : DataMem} (C : Call S w V m0 d1) {i : Nat} (hi : i < V.exts.length)
    (hext : V.extOf (reg m0 .rdx).toNat = some V.exts[i]) (hg : (reg m0 .rdx).toNat < V.written)
    {st : MachineState} (U : Cur m0 d1 st) (hpc : st.pc = Host.addrOf (k + 20))
    (hrcx : reg st.data .rcx = V.extsPtr + BitVec.ofNat 64 (40 * i))
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 V.exts[i].first)
    (hr8 : reg st.data .r8 = BitVec.ofNat 64 V.exts[i].count) :
    Eventually tr (Goal S w V m0) st := by
  obtain ⟨-, -, -, -, -, -, hn, hxnw, hxm, hx, -⟩ := C.wit
  obtain ⟨⟨e8, e16, e24, e32⟩, hok⟩ := hx i hi
  have hnw : NoWrap (V.extsPtr + BitVec.ofNat 64 (40 * i)) 40 := by
    unfold NoWrap at hxnw ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨hwf, hin⟩ := wit_region A C hnw (fun j hj ↦ by rw [addr_add]; exact hxm _ (by omega))
    (fun j hj ↦ by rw [addr_add]; exact .inr (.inl (inRange_add' hxnw (by omega)))) U.mem
    (by omega)
  let env := fEnv m0 st.data [(V.extsPtr + BitVec.ofNat 64 (40 * i), 40)] [1]
  have hm : Match env foundS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show rspOf st.data = stackBelow m0 8 + BitVec.ofInt 64 0
      rw [U.rsp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show reg st.data .rcx = (V.extsPtr + BitVec.ofNat 64 (40 * i)) + BitVec.ofInt 64 0
      rw [hrcx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine Eventually.bindR (walk_dfR hp A.lift wFound hwf hin (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial) hpc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  obtain ⟨hrsp0, hmem0, hrsp1, hmem1, hrsp2, hmem2, hrax, hsv⟩ := found_ok
  let e := V.exts[i]
  have hlen : env.load 1 16 8 = BitVec.ofNat 64 e.len :=
    KeccakF.load_of_wordAt (by show KeccakF.WordAt st.data.dmem _ _; rw [U.mem]; exact e16)
  have hptr : env.load 1 8 8 = e.ptr :=
    KeccakF.load_of_wordAt (by show KeccakF.WordAt st.data.dmem _ _; rw [U.mem]; exact e8)
  have hoffE : offS.eval env = offOf e (reg m0 .rsi).toNat (reg m0 .rdx).toNat := by
    simp only [offS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    show (reg st.data .rdx + reg st.data .r8 * reg st.data .rsi - reg st.data .rdi) * _ = _
    rw [U.rdx, U.rsi, hr8, hrdi, offOf, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_eq]
  have hl : e.len < 2 ^ 61 := hok.2.1
  have hyes : HasBlock V (reg m0 .rsi).toNat (reg m0 .rdx).toNat → (shortS (.load 1 16 8) offS).eval env = false ∧ (SBool.cmp .ult .W64 (.load 1 16 8) offS).eval env = false := by
    rintro ⟨e', off, h, hfit⟩
    rw [ite_eq_left hg, hext] at h
    obtain ⟨he, rfl⟩ := h
    obtain rfl := Option.some.inj he
    have := conds_of_bounds (len := BitVec.ofNat 64 e.len) (off := offOf e (reg m0 .rsi).toNat (reg m0 .rdx).toNat) (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit)
    rw [← hoffE, ← hlen] at this
    unfold shortS
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
    exact this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl <;> obtain ⟨hm', hc, hpc'⟩ := hh
  · refine stop_at hp A C (rsp_ptr0 hm' hrsp0) ((mem_nil hm' hwf hmem0).trans U.mem) (by simp) hpc' fun h ↦ ?_
    have hy := hyes h
    simp only [CondsOk, AllOf, and_true] at hc
    exact Bool.noConfusion (hy.2.symm.trans hc)
  · refine stop_at hp A C (rsp_ptr0 hm' hrsp1) ((mem_nil hm' hwf hmem1).trans U.mem) (by simp) hpc' fun h ↦ ?_
    have hy := hyes h
    simp only [CondsOk, AllOf, and_true] at hc
    exact Bool.noConfusion (hy.1.symm.trans hc.1)
  · -- The return of the block's address.
    have hbnd : (offOf e (reg m0 .rsi).toNat (reg m0 .rdx).toNat).toNat + Skip.blockWords ≤ e.len := by
      have := bounds_of_conds (len := BitVec.ofNat 64 e.len)
        (off := offOf e (reg m0 .rsi).toNat (reg m0 .rdx).toNat) (by
          simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true] at hc
          rw [← hoffE, ← hlen]
          exact hc)
      have hl : e.len < 2 ^ 61 := hok.2.1
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    obtain ⟨hpcR, hrspR⟩ := ret_frame C U.mem hm' hrsp2 hpc'
    refine .done _ (ret_at C (List.mem_append_left _ (List.getElem_mem hi)) hbnd
      (fun j ↦ by simp only [blocksOf, hg, ↓reduceIte, hext]; rfl) hpcR hrspR
      ((mem_nil hm' hwf hmem2).trans U.mem) (hdf.trans U.df) (fun r hr ↦ ?_) ?_)
    · rw [reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hsv hr]
      exact U.saved r hr
    · show st'.data.regs.get64 .rax = _
      rw [hm'.regs .rax _ hrax]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hptr, hoffE]
      rfl

/-- **The padding** (directive 34, `g ≥ written`): `None` panics; else the block's bounds checked,
then its address returned. -/
theorem pad_step (hp : Placed code k) {S : Nat} {w : BitVec 64} {V : WitV}
    {m0 : MachineData} (A : In tr Rd Wr S w V m0) {d1 : DataMem} (C : Call S w V m0 d1)
    (hg : ¬ (reg m0 .rdx).toNat < V.written) {st : MachineState} (U : Cur m0 d1 st)
    (hpc : st.pc = Host.addrOf (k + 34)) (hrdi : reg st.data .rdi = w) :
    Eventually tr (Goal S w V m0) st := by
  have hW := C.wit
  obtain ⟨hwm, hwnw, -, -, -, -, -, -, -, -, hpad⟩ := hW
  obtain ⟨hwf, hin⟩ := wit_region A C hwnw hwm (fun j hj ↦ .inl (inRange_add' hwnw hj)) U.mem (by omega)
  let env := fEnv m0 st.data [(w, 88)] [1]
  have hm : Match env padS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf st.data = stackBelow m0 8 + BitVec.ofInt 64 0
      rw [U.rsp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show reg st.data .rdi = w + BitVec.ofInt 64 0
      rw [hrdi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine Eventually.bindR (walk_dfR hp A.lift wPad hwf hin (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl <;> trivial) hpc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  obtain ⟨hrsp0, hmem0, hrsp1, hmem1, hrsp2, hmem2, hrsp3, hmem3, hrax, hsv⟩ := pad_ok
  have hyes : HasBlock V (reg m0 .rsi).toNat (reg m0 .rdx).toNat → (shortS (.load 1 40 8) padOffS).eval env = false ∧ (SBool.cmp .ult .W64 (.load 1 40 8) padOffS).eval env = false ∧
      (SBool.cmp .eq .W64 (.load 1 24 8) (.lit 18446744073709551615)).eval env = false := by
    rintro ⟨e, off, h, hfit⟩
    rw [ite_eq_right hg] at h
    obtain ⟨he, rfl⟩ := h
    rw [he] at hpad
    obtain ⟨⟨c, hcn, hcw⟩, ⟨-, e16, -, e32⟩, hok⟩ := hpad
    have hw : ∀ o v, KeccakF.WordAt d1 (w + BitVec.ofNat 64 24 + BitVec.ofNat 64 o) v → env.load 1 (24 + o) 8 = v := fun o v h ↦
      KeccakF.load_of_wordAt (by
        show KeccakF.WordAt st.data.dmem (w + BitVec.ofNat 64 (24 + o)) v
        rw [U.mem, ← addr_add]
        exact h)
    have hcap : env.load 1 24 8 = c := KeccakF.load_of_wordAt (by show KeccakF.WordAt st.data.dmem _ _; rw [U.mem]; exact hcw)
    have hl : e.len < 2 ^ 61 := hok.2.1
    have hoffE : padOffS.eval env = padOff e (reg m0 .rsi).toNat := by
      simp only [padOffS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg st.data .rsi * env.load 1 56 8 * _ = _
      rw [U.rsi, hw 32 _ e32, padOff, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have := conds_of_bounds (len := BitVec.ofNat 64 e.len) (off := padOff e (reg m0 .rsi).toNat) (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit)
    rw [← hoffE, ← hw 16 _ e16] at this
    unfold shortS
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
    exact ⟨this.1, this.2, by rw [hcap]; exact beq_eq_false_iff_ne.mpr hcn⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl <;> obtain ⟨hm', hc, hpc'⟩ := hh
  · refine stop_at hp A C (rsp_ptr0 hm' hrsp0) ((mem_nil hm' hwf hmem0).trans U.mem) (by simp) hpc' fun h ↦ ?_
    have hy := hyes h
    simp only [CondsOk, AllOf, and_true] at hc
    exact Bool.noConfusion (hy.2.2.symm.trans hc)
  · refine stop_at hp A C (rsp_ptr0 hm' hrsp1) ((mem_nil hm' hwf hmem1).trans U.mem) (by simp) hpc' fun h ↦ ?_
    have hy := hyes h
    simp only [CondsOk, AllOf, and_true] at hc
    exact Bool.noConfusion (hy.2.1.symm.trans hc.1)
  · refine stop_at hp A C (rsp_ptr0 hm' hrsp2) ((mem_nil hm' hwf hmem2).trans U.mem) (by simp) hpc' fun h ↦ ?_
    have hy := hyes h
    simp only [CondsOk, AllOf, and_true] at hc
    exact Bool.noConfusion (hy.1.symm.trans hc.1)
  · -- The return of the padding's block.
    have hcap : (Sym.load 1 24 8).eval env ≠ noneCap := by
      simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true] at hc
      intro h
      have h3 := hc.2.2
      rw [h] at h3
      exact absurd h3 (by simp [Sym.eval, noneCap])
    revert hpad
    cases hp' : V.pad with
    | none =>
      intro hpad
      exact absurd (KeccakF.load_of_wordAt (env := env) (by
        show KeccakF.WordAt st.data.dmem _ _; rw [U.mem]; exact hpad)) hcap
    | some e =>
      rintro ⟨-, ⟨e8, e16, e24, e32⟩, hok⟩
      have hw : ∀ o v, KeccakF.WordAt d1 (w + BitVec.ofNat 64 24 + BitVec.ofNat 64 o) v →
          env.load 1 (24 + o) 8 = v := fun o v h ↦
        KeccakF.load_of_wordAt (by
          show KeccakF.WordAt st.data.dmem (w + BitVec.ofNat 64 (24 + o)) v
          rw [U.mem, ← addr_add]
          exact h)
      have hptr : env.load 1 32 8 = e.ptr := hw 8 _ e8
      have hlen : env.load 1 40 8 = BitVec.ofNat 64 e.len := hw 16 _ e16
      have hcnt : env.load 1 56 8 = BitVec.ofNat 64 e.count := hw 32 _ e32
      have hoffE : padOffS.eval env = padOff e (reg m0 .rsi).toNat := by
        simp only [padOffS, Sym.eval, BinOp.apply, low_W64, ext_W64]
        show reg st.data .rsi * env.load 1 56 8 * _ = _
        rw [U.rsi, hcnt, padOff, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hbnd : (padOff e (reg m0 .rsi).toNat).toNat + Skip.blockWords ≤ e.len := by
        have := bounds_of_conds (len := BitVec.ofNat 64 e.len) (off := padOff e (reg m0 .rsi).toNat) (by
          simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true] at hc
          rw [← hoffE, ← hlen]
          exact ⟨hc.1, hc.2.1⟩)
        have hl : e.len < 2 ^ 61 := hok.2.1
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      obtain ⟨hpcR, hrspR⟩ := ret_frame C U.mem hm' hrsp3 hpc'
      refine .done _ (ret_at C (e := e) (by simp [hp']) hbnd
        (fun j ↦ by simp only [blocksOf, hg, ↓reduceIte, hp']) hpcR hrspR
        ((mem_nil hm' hwf hmem3).trans U.mem) (hdf.trans U.df) (fun r hr ↦ ?_) ?_)
      · rw [reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hsv hr]
        exact U.saved r hr
      · show st'.data.regs.get64 .rax = _
        rw [hm'.regs .rax _ hrax]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hptr, hoffE]
        rfl

/-- **In the search** (directive `d`: 10, its head, or 13, the extent's load), extent `i` next:
RCX 40 bytes before its header, RAX the 40-byte count of the extents left, every extent before it
ending at or before `g`. -/
structure Srch (k d : Nat) (V : WitV) (m0 : MachineData) (d1 : DataMem) (i : Nat)
    (st : MachineState) : Prop extends Cur m0 d1 st where
  pc : st.pc = Host.addrOf (k + d)
  rcx : reg st.data .rcx + 40#64 = V.extsPtr + BitVec.ofNat 64 (40 * i)
  rax : reg st.data .rax = BitVec.ofNat 64 (40 * (V.exts.length - i))
  le : i ≤ V.exts.length
  before : ∀ j (hj : j < i),
    ¬ (reg m0 .rdx).toNat < (V.exts[j]'(by omega)).first + (V.exts[j]'(by omega)).count

omit [Host] in
theorem rcx_alias {x b : BitVec 64} (h : x + 40#64 = b) : x = b + BitVec.ofInt 64 (-40) := by
  rw [← h, show BitVec.ofInt 64 (-40) = -40#64 from rfl, BitVec.add_assoc]
  simp

/-- **The search's head** (`wTest`): no extent left panics; else on to the extent's load. -/
theorem test_step (hp : Placed code k) {S : Nat} {w : BitVec 64} {V : WitV}
    {m0 : MachineData} (A : In tr Rd Wr S w V m0) {d1 : DataMem} (C : Call S w V m0 d1) (hg : (reg m0 .rdx).toNat < V.written) {i : Nat} {st : MachineState}
    (T : Srch k 10 V m0 d1 i st)
    (cont : i < V.exts.length → ∀ st', Srch k 13 V m0 d1 i st' →
      Eventually tr (Goal S w V m0) st') :
    Eventually tr (Goal S w V m0) st := by
  have hn : 40 * V.exts.length < 2 ^ 64 := C.wit.2.2.2.2.2.2.1
  have hwf := fenv_wf0 C.stack C.hS (m := st.data) (T.mem ▸ C.kept)
  have hin := fenv_in (m := st.data) (rest := []) (ro := []) A C.stack C.hS (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h (Nat.not_lt_zero _)
  let env := fEnv m0 st.data [] []
  have hm : Match env testS st.data :=
    match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = stackBelow m0 8 + BitVec.ofInt 64 0
      rw [T.rsp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
      trivial trivial trivial
  refine Eventually.bindR (walk_dfR hp A.lift wTest hwf hin (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) T.pc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  obtain ⟨hrsp, hmem, hkeep⟩ := test_ok
  have hrax0 : (reg st.data .rax == 0#64) = decide (i = V.exts.length) := by
    rw [T.rax]
    by_cases hi : i = V.exts.length
    · simp [hi]
    · have : BitVec.ofNat 64 (40 * (V.exts.length - i)) ≠ 0#64 := fun h ↦ by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have hle := T.le
        simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
        omega
      simp [hi, this]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl <;> obtain ⟨hm', hc, hpc'⟩ := hh
  all_goals
    have hk : ∀ r ∈ (Reg64.rax :: .rcx :: .rsi :: .rdx :: savedRegs), reg st'.data r = reg st.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
    have hmem' := (mem_nil hm' hwf hmem).trans T.mem
  · refine stop_at hp A C (rsp_ptr0 hm' hrsp) hmem' (by simp) hpc' ?_
    simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true, Sym.eval, BinOp.apply,
      ext_W64, BitVec.and_self] at hc
    have h0 : (reg st.data .rax == 0#64) = true := hc
    rw [hrax0, decide_eq_true_eq] at h0
    rintro ⟨e, off, h, -⟩
    rw [ite_eq_left hg] at h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some h.1)
    have h1 : V.exts.find? (fun e ↦ decide ((reg m0 .rdx).toNat < e.first + e.count)) = some V.exts[j] := h.1
    have h2 := List.find?_some h1
    exact T.before j (by omega) (of_decide_eq_true h2)
  · simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true, Sym.eval, BinOp.apply,
      ext_W64, BitVec.and_self] at hc
    have hi : i < V.exts.length := by
      have := T.le
      have h0 : (reg st.data .rax == 0#64) = false := hc
      rw [hrax0] at h0
      simp at h0
      omega
    refine cont hi st' ⟨⟨rsp_ptr0 hm' hrsp, hmem', hdf.trans T.df, ?_, ?_, fun r hr ↦ ?_⟩, hpc', ?_, ?_,
      T.le, T.before⟩
    · rw [hk .rsi (by simp)]; exact T.rsi
    · rw [hk .rdx (by simp)]; exact T.rdx
    · rw [hk r (by simp [hr])]; exact T.saved r hr
    · rw [hk .rcx (by simp)]; exact T.rcx
    · rw [hk .rax (by simp)]; exact T.rax

/-- **The search**, from extent `i` on: an extent that ends after `g` is found (`found_step`), none
left panics. -/
theorem search_step (hp : Placed code k) {S : Nat} {w : BitVec 64} {V : WitV}
    {m0 : MachineData} (A : In tr Rd Wr S w V m0) {d1 : DataMem} (C : Call S w V m0 d1) (hg : (reg m0 .rdx).toNat < V.written) :
    ∀ e i (st : MachineState), V.exts.length - i = e → Srch k 10 V m0 d1 i st →
      Eventually tr (Goal S w V m0) st := by
  obtain ⟨-, -, -, -, -, -, hn, hxnw, hxm, hx, -⟩ := C.wit
  intro e
  induction e with
  | zero =>
    intro i st he T
    exact test_step hp A C hg T fun hi ↦ by omega
  | succ e ih =>
    intro i st he T
    refine test_step hp A C hg T fun hi st1 L ↦ ?_
    obtain ⟨⟨e8, e16, e24, e32⟩, hok⟩ := hx i hi
    let ex := V.exts[i]
    have hnw : NoWrap (V.extsPtr + BitVec.ofNat 64 (40 * i)) 40 := by
      unfold NoWrap at hxnw ⊢
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    obtain ⟨hwf, hin⟩ := wit_region A C hnw (fun j hj ↦ by rw [addr_add]; exact hxm _ (by omega))
      (fun j hj ↦ by rw [addr_add]; exact .inr (.inl (inRange_add' hxnw (by omega)))) L.mem
      (by omega)
    let env := fEnv m0 st1.data [(V.extsPtr + BitVec.ofNat 64 (40 * i), 40)] [1]
    have hm : Match env loadS st1.data := by
      refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
      · show rspOf st1.data = stackBelow m0 8 + BitVec.ofInt 64 0
        rw [L.rsp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · exact rcx_alias L.rcx
    have hld : ∀ o v, KeccakF.WordAt d1 (V.extsPtr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 o) v →
        env.load 1 o 8 = v := fun o v h ↦
      KeccakF.load_of_wordAt (by show KeccakF.WordAt st1.data.dmem _ _; rw [L.mem]; exact h)
    have hfirst : env.load 1 24 8 = BitVec.ofNat 64 ex.first := hld 24 _ e24
    have hcount : env.load 1 32 8 = BitVec.ofNat 64 ex.count := hld 32 _ e32
    have hend : (Sym.bin .add .W64 (.load 1 32 8) (.load 1 24 8)).eval env =
        BitVec.ofNat 64 (ex.first + ex.count) := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hfirst, hcount, BitVec.ofNat_add, BitVec.add_comm]
    have hlt : ((reg m0 .rdx).ult (BitVec.ofNat 64 (ex.first + ex.count))) =
        decide ((reg m0 .rdx).toNat < ex.first + ex.count) := by
      rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok.1]
    refine Eventually.bindR (walk_dfR hp A.lift wLoad hwf hin (fun lf hlf ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial) L.pc hm) fun st2 ⟨lf, hlf, hh, hdf⟩ ↦ ?_
    obtain ⟨hrsp, hmem, hkeep, hrcx, hrax, hrdi, hr8⟩ := load_ok
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    have hrdx : (Sym.reg .rdx).eval env = reg m0 .rdx := L.rdx
    rcases hlf with rfl | rfl <;> obtain ⟨hm', hc, hpc'⟩ := hh <;>
      simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true] at hc
    all_goals
      have hk : ∀ r ∈ (Reg64.rsi :: .rdx :: savedRegs), reg st2.data r = reg st1.data r :=
        fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
      have hmem' := (mem_nil hm' hwf hmem).trans L.mem
      have hrcx' : reg st2.data .rcx = 40#64 + reg st1.data .rcx := by
        show st2.data.regs.get64 .rcx = _
        rw [hm'.regs .rcx _ hrcx]
        rfl
    · -- Extent `i` ends at or before `g`: on to the next.
      have hge : ¬ (reg m0 .rdx).toNat < ex.first + ex.count := by
        have h2 : (!((reg m0 .rdx).ult (BitVec.ofNat 64 (ex.first + ex.count)))) = true := by
          rw [← hrdx, ← hend]; exact hc
        rw [hlt] at h2
        simpa using h2
      refine ih (i + 1) st2 (by omega) ⟨⟨rsp_ptr0 hm' hrsp, hmem', hdf.trans L.df, ?_, ?_,
        fun r hr ↦ ?_⟩, hpc', ?_, ?_, hi, fun j hj ↦ ?_⟩
      · rw [hk .rsi (by simp)]; exact L.rsi
      · rw [hk .rdx (by simp)]; exact L.rdx
      · rw [hk r (by simp [hr])]; exact L.saved r hr
      · rw [hrcx', Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc, ← L.rcx]
        ac_rfl
      · show st2.data.regs.get64 .rax = _
        rw [hm'.regs .rax _ hrax]
        show BitVec.ofNat 64 18446744073709551576 + reg st1.data .rax = _
        rw [L.rax, show 40 * (V.exts.length - i) = 40 * (V.exts.length - (i + 1)) + 40 by omega,
          BitVec.ofNat_add, show BitVec.ofNat 64 18446744073709551576 = -BitVec.ofNat 64 40 from rfl]
        rw [BitVec.add_comm]
        simp [BitVec.add_assoc]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact L.before j hj
        · exact hge
    · -- Extent `i` ends after `g`: found.
      have hgt : (reg m0 .rdx).toNat < ex.first + ex.count := by
        have h2 : (!((reg m0 .rdx).ult (BitVec.ofNat 64 (ex.first + ex.count)))) = false := by
          rw [← hrdx, ← hend]; exact hc
        rw [hlt] at h2
        simpa using h2
      refine found_step hp A C hi (extOf_eq hi hgt L.before) hg
        ⟨rsp_ptr0 hm' hrsp, hmem', hdf.trans L.df, ?_, ?_, fun r hr ↦ ?_⟩ hpc' ?_ ?_ ?_
      · rw [hk .rsi (by simp)]; exact L.rsi
      · rw [hk .rdx (by simp)]; exact L.rdx
      · rw [hk r (by simp [hr])]; exact L.saved r hr
      · rw [hrcx', BitVec.add_comm, L.rcx]
      · show st2.data.regs.get64 .rdi = _
        rw [hm'.regs .rdi _ hrdi]
        exact hfirst
      · show st2.data.regs.get64 .r8 = _
        rw [hm'.regs .r8 _ hr8]
        exact hcount

/-- **A call of `Witness::layer`**, under `tr`, returns the block, or stops, and it stops only if the block does not exist. -/
theorem layer_runR (hp : Placed code k) {S : Nat} (hS : 16 ≤ S) {w : BitVec 64} {V : WitV} {m0 : MachineData} (A : In tr Rd Wr S w V m0) (hst : StackOk m0 S) (hrdi : reg m0 .rdi = w)
    (hW : WitAt w V m0.dmem) (hap : ∀ p, scratchRet m0 S p → ¬ WitFp w V p) (hdf : m0.df = false) :
    Eventually tr (Goal S w V m0) ⟨m0, Kraken.label! Skip.layerLabel⟩ := by
  rw [show Skip.layerLabel = entryLabel from rfl, hp.label entry_at,
    show entryOffset = 0 from rfl, Nat.add_zero]
  have hwnw : NoWrap w 88 := hW.2.1
  have hwf : (fEnv m0 m0 [(w, 88)] [1]).WFRo :=
    fenv_wf hst hS (fun _ h ↦ h) (by omega) hwnw hW.1 fun i hi h ↦
      hap _ h (.inl (inRange_add' hwnw hi))
  have hin : ProverAsm.Runtime.EnvIn Rd Wr (fEnv m0 m0 [(w, 88)] [1]) :=
    fenv_in A hst hS (fun r hr ↦ by rw [List.mem_singleton] at hr; subst hr; exact fun i hi ↦ .inl (inRange_add' hwnw hi))
      fun j hj ↦ by rw [show j = 0 from Nat.lt_one_iff.mp hj]; exact List.mem_singleton_self _
  let env := fEnv m0 m0 [(w, 88)] [1]
  have hm : Match env entryS m0 := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf m0 = stackBelow m0 8 + BitVec.ofInt 64 8
      unfold stackBelow
      rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel]
    · show reg m0 .rdi = w + BitVec.ofInt 64 0
      rw [hrdi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine (walk_dfR hp A.lift wEntry hwf hin (st := ⟨m0, Host.addrOf (k + 0)⟩) (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) rfl hm).bindR fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  obtain ⟨hrsp0, hmem0, hrdi0, hk0, hrsp1, hmem1, hk1, hrcx1, hrax1⟩ := entry_ok
  have hst8 : StackOk m0 8 := ProverX64V3Clmul.Runtime.StackOk.mono hst (by omega)
  have hF : (stackBelow m0 8).toNat = (rspOf m0).toNat - 8 := Calib.stackBelow_toNat hst8.1
  -- After the push: memory the entry's but for the pushed word, the witness in place.
  have hcall : ∀ {Sx : SState}, Match env Sx st1.data → Sx.mem = [⟨0, 0, 8, .reg .rax⟩] →
      Call S w V m0 st1.data.dmem := by
    intro Sx hm1 hmx
    have hsame : SameOutside m0.dmem st1.data.dmem (InRange (stackBelow m0 8) 8) := by
      intro p hp'
      refine hm1.get?_mem0_ro hwf fun ⟨w', hw', b, sz, hbs, h1, h2⟩ ↦ hp' ?_
      rw [hmx, List.mem_singleton] at hw'
      subst hw'
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hbs
      obtain ⟨rfl, rfl⟩ := hbs
      have := hst8.2.1
      rw [NativeRustcX64.Sym.inRange_iff (by rw [hF]; omega)]
      exact ⟨by omega, by omega⟩
    have hfp : ∀ p, InRange (stackBelow m0 8) 8 p → ¬ WitFp w V p := fun p h hw ↦ by
      refine hap p ?_ hw
      have := hst.1
      have := hst.2.1
      rw [NativeRustcX64.Sym.inRange_iff (by rw [hF]; omega), hF] at h
      rw [KeccakGkr.scratchRet_iff hst.1 hst.2.1]
      omega
    exact ⟨hS, hst, hsame, hm1.kept_ro hwf, witFrame w V m0.dmem st1.data.dmem hW
      fun p hp' ↦ hsame p (fun h ↦ hfp p h hp'), hap⟩
  have hcur : ∀ {Sx : SState}, Match env Sx st1.data → Sx.reg .rsp = some (.ptr 0 0) →
      keepsAll Sx (.rsi :: .rdx :: savedRegs) = true → Cur m0 st1.data.dmem st1 := by
    intro Sx hm1 hr hk
    have hk' : ∀ r ∈ (Reg64.rsi :: .rdx :: savedRegs), reg st1.data r = reg m0 r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk hr
    exact ⟨rsp_ptr0 hm1 hr, rfl, hdf1.trans hdf, hk' .rsi (by simp), hk' .rdx (by simp),
      fun r hr ↦ hk' r (by simp [hr])⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl <;> obtain ⟨hm1, hc, hpc1⟩ := hh <;>
    simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true] at hc
  · -- `g ≥ written`: the padding.
    have hwr : (Sym.load 1 80 8).eval env = BitVec.ofNat 64 V.written := KeccakF.load_of_wordAt hW.2.2.2.2.1
    have hg : ¬ (reg m0 .rdx).toNat < V.written := by
      have h2 : (!((reg m0 .rdx).ult (BitVec.ofNat 64 V.written))) = true := by
        rw [← hwr]; exact hc
      rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW.2.2.2.2.2.1] at h2
      simpa using h2
    exact pad_step hp A (hcall hm1 hmem0) hg (hcur hm1 hrsp0 hk0) hpc1 (by
      show st1.data.regs.get64 .rdi = _
      rw [hm1.regs .rdi _ hrdi0]
      show w + BitVec.ofInt 64 0 = w
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  · -- `g < written`: the search, from the first extent.
    have hwr : (Sym.load 1 80 8).eval env = BitVec.ofNat 64 V.written := KeccakF.load_of_wordAt hW.2.2.2.2.1
    have hg : (reg m0 .rdx).toNat < V.written := by
      have h2 : (!((reg m0 .rdx).ult (BitVec.ofNat 64 V.written))) = false := by
        rw [← hwr]; exact hc
      rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW.2.2.2.2.2.1] at h2
      simpa using h2
    have hptr : env.load 1 8 8 = V.extsPtr := KeccakF.load_of_wordAt hW.2.2.1
    have hlen : env.load 1 16 8 = BitVec.ofNat 64 V.exts.length := KeccakF.load_of_wordAt hW.2.2.2.1
    have hn : 40 * V.exts.length < 2 ^ 64 := hW.2.2.2.2.2.2.1
    refine search_step hp A (hcall hm1 hmem1) hg _ 0 st1 rfl
      ⟨hcur hm1 hrsp1 hk1, hpc1, ?_, ?_, Nat.zero_le _, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    · show st1.data.regs.get64 .rcx + 40#64 = _
      rw [hm1.regs .rcx _ hrcx1]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hptr, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        BitVec.add_comm (18446744073709551576#64), BitVec.add_assoc,
        show (18446744073709551576#64 : BitVec 64) + 40#64 = 0#64 from rfl, BitVec.add_zero]
    · show st1.data.regs.get64 .rax = _
      rw [hm1.regs .rax _ hrax1]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hlen, Nat.sub_zero, show shiftCount Width.W64 3#64 = 3 from rfl,
        BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = 8#64 from rfl,
        show 40 * V.exts.length = V.exts.length * 8 + V.exts.length * 8 * 4 by ring]
      simp only [BitVec.ofNat_add, BitVec.ofNat_mul]

/-- **A call of `Witness::layer`** returns the block, or stops, and it stops only if the block does not exist. -/
theorem layer_run (hp : Placed code k) {S : Nat} (hS : 16 ≤ S) {w : BitVec 64} {V : WitV} {m0 : MachineData} (hst : StackOk m0 S) (hrdi : reg m0 .rdi = w)
    (hW : WitAt w V m0.dmem) (hap : ∀ p, scratchRet m0 S p → ¬ WitFp w V p) (hdf : m0.df = false) :
    Eventually (step1 Host.exe) (Goal S w V m0) ⟨m0, Kraken.label! Skip.layerLabel⟩ :=
  layer_runR (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) hp hS ⟨.plain, fun _ _ ↦ trivial, fun _ _ ↦ ⟨trivial, trivial⟩⟩ hst hrdi hW hap hdf

/-- **`Witness::layer` returns each block that the witness has**, in a run within the witness's bytes and the call's stack. -/
theorem layer_hasR (hp : Placed code k) {S : Nat} (hS : 16 ≤ S) {w : BitVec 64} {V : WitV} {m0 : MachineData} (A : In tr Rd Wr S w V m0) (hst : StackOk m0 S)
    (hrdi : reg m0 .rdi = w) (hhas : HasBlock V (reg m0 .rsi).toNat (reg m0 .rdx).toNat) (hW : WitAt w V m0.dmem)
    (hap : ∀ p, scratchRet m0 S p → ¬ WitFp w V p) (hdf : m0.df = false) :
    Eventually tr (RetOf (Skip.LayerPost S (WitFp w V) (blocksOf V)) m0) ⟨m0, Kraken.label! Skip.layerLabel⟩ :=
  (layer_runR hp hS A hst hrdi hW hap hdf).monoR fun _ h ↦ h.resolve_right fun h ↦ h.2 hhas

/-- **`Witness::layer` meets its contract**, for any bound on `g`, with `16` bytes of stack. -/
theorem layer_spec (hp : Placed code k) {S : Nat} (hS : 16 ≤ S) (w : BitVec 64)
    (V : WitV) (bound : Nat) :
    Skip.LayerSpec S w (WitAt w V) (WitFp w V) bound (blocksOf V) :=
  fun _ ⟨hst, hrdi, _, hW, hap, hdf⟩ ↦ (layer_run hp hS hst hrdi hW hap hdf).mono fun _ h ↦ h.imp_right And.left

/-- **`Witness::layer` returns each block that the witness has** (`HasBlock`), with `16` bytes of stack. -/
theorem layer_has (hp : Placed code k) {S : Nat} (hS : 16 ≤ S) (w : BitVec 64) (V : WitV) :
    Skip.LayerHas S w (WitAt w V) (WitFp w V) (HasBlock V) (blocksOf V) :=
  fun _ ⟨hst, hrdi, hhas, hW, hap, hdf⟩ ↦ (layer_run hp hS hst hrdi hW hap hdf).mono fun _ h ↦ h.resolve_right fun h ↦ h.2 hhas

omit [Host] in
/-- **A full witness has each written block of each of its rounds.** -/
theorem WitV.Full.has {V : WitV} {rounds : Nat} (h : V.Full rounds) {round g : Nat} (hr : round < rounds) (hg : g < V.written) :
    HasBlock V round g := by
  obtain ⟨e, he, h1, h2⟩ := h.cover g hg
  have hf : V.extOf g = some e := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact extOf_eq hi h2 fun j hj ↦ by
      have := List.pairwise_iff_getElem.mp h.sorted j i (by omega) hi hj
      omega
  refine ⟨e, offOf e round g, by rw [ite_eq_left hg]; exact ⟨hf, rfl⟩, ?_⟩
  obtain ⟨hl, hl61⟩ := h.len e he
  -- The block's index in the extent.
  have hidx : g + e.count * round - e.first + 1 ≤ rounds * e.count := by
    have := Nat.mul_le_mul_left e.count hr
    rw [Nat.mul_succ] at this
    rw [Nat.mul_comm rounds]
    omega
  have hb : (g + e.count * round - e.first + 1) * 12800 ≤ e.len := by
    rw [hl]; exact Nat.mul_le_mul_right _ hidx
  have hoff : offOf e round g = BitVec.ofNat 64 ((g + e.count * round - e.first) * 12800) := by
    unfold offOf
    rw [BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    rw [BitVec.sub_eq_iff_eq_add, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
  rw [hoff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show _ + 12800 ≤ _
  omega

end

end ProverX64V3Clmul.KeccakGkr.WitLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.WitLayer.layer_has
#guard_axioms ProverX64V3Clmul.KeccakGkr.WitLayer.layer_hasR
#guard_axioms ProverX64V3Clmul.KeccakGkr.WitLayer.WitV.Full.has
