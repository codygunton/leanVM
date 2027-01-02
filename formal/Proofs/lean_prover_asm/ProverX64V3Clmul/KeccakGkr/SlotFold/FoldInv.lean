module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldRun
public import ProverX64V3Clmul.KeccakGkr.SlotFold.Next

/-!
# `slot_sumcheck`'s `fold`: the cuts' facts

The facts at the cuts of `FoldExec`, and `nextPre_of`: `next`'s precondition at a call from the
frame, its result at `Fb + ro` and its iterator at `Fb + io` (`Fb` the frame's base, the entry's RSP
less `400`).

- `ItG`, `EG`: the ghosts of `next`'s results: the iterator's front, range and back, an entry's
  limbs.
- `P1`: after the first `next`; `PF`, `PM`, `PB` at `f1C`, `mC`, `bC`.
- `Loop L`: the loop with `L` entries stored; `PH`, `PL`, `PR`, `PS` at `hC`, `lC`, `rC`, `sC`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre Area item pairAt FmAt NextPre
  nextTable)

@[expose] public section

/-- The frame's base: the entry's RSP less `400`. -/
abbrev Fb (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 400

/-- `next`'s iterator in the loop. -/
abbrev itA (m0 : MachineData) : BitVec 64 := Fb m0 + 232#64

/-- **At cut `A` of `fold`** with the facts `P`: of the entry's data memory, the runtime's may be gone. -/
abbrev AtF [Host] (k S : Nat) (σ : RtState) (m0 : MachineData) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 400 (Out S σ m0) (HB σ m0) A P g st (rtRel σ.own)

/-- **The iterator's word ghosts** after `j ≥ 1` entries: the front (`25`), its range (`26`, `28`),
the back none (`29`). -/
structure ItG (T : BitVec 64) (j : Nat) (g : Nat → BitVec 64) : Prop where
  front : g 25 = pairAt T ((j - 1) / 64)
  start : g 26 = BitVec.ofNat 64 ((j - 1) % 64 + 1)
  stop : g 28 = 64#64
  back : g 29 = 0#64

/-- **An entry's limbs** in ghosts `30` to `32`. -/
structure EG (e : E) (g : Nat → BitVec 64) : Prop where
  c0 : g 30 = (ProverAsm.Mle.F192.ofE e).c0
  c1 : g 31 = (ProverAsm.Mle.F192.ofE e).c1
  c2 : g 32 = (ProverAsm.Mle.F192.ofE e).c2

/-- **After the first `next`**: the first entry, the iterator at `48` after it (`c` in `33` to `35`,
the slice in `36`, `37`, `&c` in `38`), `malloc`'s GOT slot. -/
structure P1 [Kraken.Labels] (T cp : BitVec 64) (tab : List E) (c : E) (g : Nat → BitVec 64) :
    Prop where
  labs : g 18 = gotAddr "malloc"
  it : ItG T 1 g
  ent : EG (item tab c 0) g
  c0 : g 33 = (ProverAsm.Mle.F192.ofE c).c0
  c1 : g 34 = (ProverAsm.Mle.F192.ofE c).c1
  c2 : g 35 = (ProverAsm.Mle.F192.ofE c).c2
  cur : g 36 = pairAt T 1
  last : g 37 = pairAt T (tab.length / 128)
  cref : g 38 = cp

/-- At the entry. -/
def PE [Kraken.Labels] (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = gotAddr "malloc" ∧ d.df = false

/-- At `f1C`: `Some`, the run. -/
def PF [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (T cp : BitVec 64)
    (tab : List E) (c : E) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P1 T cp tab c g ∧ g 27 = 1#64 ∧ d.df = false ∧ Run rt S σ m0 [] d

/-- At `mC`: the capacity `64`, the block or the null pointer. -/
def PM [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (T cp : BitVec 64)
    (tab : List E) (c : E) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P1 T cp tab c g ∧ d.df = false ∧ g 20 = 64#64 ∧
    ((g 19 = 0 ∧ Run rt S σ m0 [] d) ∨ (g 19 ≠ 0 ∧ Run rt S σ m0 [(g 19, 1536)] d))

/-- At `bC`: the block. -/
def PB [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (T cp : BitVec 64)
    (tab : List E) (c : E) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P1 T cp tab c g ∧ d.df = false ∧ g 20 = 64#64 ∧ g 19 ≠ 0 ∧ Run rt S σ m0 [(g 19, 1536)] d

/-- **The loop with `L` entries stored**: the length (`23`), RBP (`21`) and R12 (`22`), the block
(`19`) of `cap` (`20`) entries, live and born, holding the first `L` entries. -/
structure Loop [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData)
    (tab : List E) (c : E) (L : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  labs : g 18 = gotAddr "malloc"
  df : d.df = false
  one : 1 ≤ L
  le : L ≤ N tab
  len : g 23 = BitVec.ofNat 64 L
  rbp : g 21 = BitVec.ofNat 64 (L + 1)
  r12 : g 22 = BitVec.ofNat 64 (24 * (L - 1))
  cap : L ≤ (g 20).toNat
  ne : g 19 ≠ 0
  run : Run rt S σ m0 [(g 19, 24 * (g 20).toNat)] d
  ents : ∀ i < L, EAt d.dmem (g 19 + BitVec.ofNat 64 (24 * i)) (item tab c i)

/-- At `hC`: the iterator after `L` entries. -/
def PH [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (T cp : BitVec 64)
    (tab : List E) (c : E) (L : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Loop rt S σ m0 tab c L g d ∧ FmAt d.dmem (itA m0) T cp (tab.length / 128) c L

/-- At `lC`: `Some(item L)` (the tag `27`), the entry, the iterator after it, or `None` at the
end. -/
def PL [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (T cp : BitVec 64)
    (tab : List E) (c : E) (L : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Loop rt S σ m0 tab c L g d ∧
    ((L < N tab ∧ g 27 = 1#64 ∧ EG (item tab c L) g ∧ ItG T (L + 1) g ∧
      FmAt d.dmem (itA m0) T cp (tab.length / 128) c (L + 1)) ∨ (L = N tab ∧ g 27 = 0#64))

/-- At `rC`: entry `L` in hand, room for it. -/
def PR [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (T cp : BitVec 64)
    (tab : List E) (c : E) (L : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Loop rt S σ m0 tab c L g d ∧ L < N tab ∧ L < (g 20).toNat ∧ EG (item tab c L) g ∧
    FmAt d.dmem (itA m0) T cp (tab.length / 128) c (L + 1)

/-- At `sC`: as `rC`, the slot (`24`) `ptr + 24 L`. -/
def PS [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (T cp : BitVec 64)
    (tab : List E) (c : E) (L : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ m0 T cp tab c L g d ∧ g 24 = g 19 + BitVec.ofNat 64 (24 * L)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T cp : BitVec 64}
  {tab : List E} {c : E} {m0 d : MachineData}

/-- The frame's base as a number. -/
theorem fb_toNat (hn : Nums S m0 T cp tab) : (Fb m0).toNat = (rspOf m0).toNat - 400 :=
  toNat_sub_of_le (by have := hn.r0; omega)

/-- An address in the frame as a number. -/
theorem fb_add (hn : Nums S m0 T cp tab) {o : Nat} (ho : o < 408) :
    (Fb m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 400 + o := by
  rw [toNat_add_of_lt (by
    rw [fb_toNat hn]; have := hn.top; have := hn.r0; omega), fb_toNat hn]

/-- **Bytes of the entry's stack are data memory** later. -/
theorem stack_mapped (hpre : FoldPre rt S σ T cp tab c m0)
    (hk : ∀ p, (m0.dmem.get? p).isSome → ¬ σ.own p → (d.dmem.get? p).isSome)
    {a : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - (S + 400) ≤ a.toNat)
    (h2 : a.toNat + n ≤ (rspOf m0).toNat + 8) : Mapped d.dmem a n := fun i hi ↦ by
  have hT := hpre.rt.1.1
  have htop := hpre.rt.1.2.1
  have := hpre.rt.1.2.2 (a.toNat + i - ((rspOf m0).toNat - (S + 400))) (by omega)
  rw [show rspOf m0 - BitVec.ofNat 64 (S + 400) +
      BitVec.ofNat 64 (a.toNat + i - ((rspOf m0).toNat - (S + 400))) =
      a + BitVec.ofNat 64 i from by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_of_lt (by rw [toNat_sub_of_le hT]; omega), toNat_sub_of_le hT,
      toNat_add_of_lt (by omega)]
    omega] at this
  refine hk _ this (hpre.rt.2.2.2.1 _ ?_)
  rw [scratchRet_iff hT htop, toNat_add_of_lt (by omega)]
  omega

/-- A pair's address is no null pointer. -/
theorem pair_ne (hpre : FoldPre rt S σ T cp tab c m0) {j : Nat} (hj : j ≤ tab.length / 128) :
    pairAt T j ≠ 0 := fun h ↦ by
  have h1 := hpre.tLt
  have h0 := hpre.t0
  have hj' : 3072 * j ≤ 24 * tab.length := by
    have := Nat.mul_div_le tab.length 128
    omega
  have := congrArg BitVec.toNat h
  rw [pairAt, toNat_add_of_lt (by omega)] at this
  exact h0 (BitVec.eq_of_toNat_eq (by simp at this ⊢; omega))

omit [Kraken.Labels] in
/-- `fold`'s entry `i`, the model's. -/
theorem foldSlots_getD {i : Nat} (hi : i < N tab) :
    (ProverAsm.Model.KeccakGkr.foldSlots tab.toArray c).getD i 0 = item tab c i := by
  have hs : i < tab.toArray.size / 128 * 64 := by simp only [List.size_toArray]; unfold N at hi; omega
  simp only [ProverAsm.Model.KeccakGkr.foldSlots, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    hs, ↓reduceDIte, Option.getD_some, item]
  simp [List.getD_eq_getElem?_getD]

/-- **`next`'s precondition at a call** from the frame: RSP the frame's base, the result at
`Fb + ro`, the iterator at `Fb + io` after `k` entries. -/
theorem nextPre_of (hpre : FoldPre rt S σ T cp tab c m0) {bl : List (BitVec 64 × Nat)}
    (hrun : Run rt S σ m0 bl d) (hr : rspOf d = Fb m0) {ro io : Nat}
    (hro : reg d .rdi = Fb m0 + BitVec.ofNat 64 ro) (hio : reg d .rsi = Fb m0 + BitVec.ofNat 64 io)
    (h8 : 8 ≤ ro) (h8' : 8 ≤ io) (hro4 : ro + 32 ≤ 400) (hio4 : io + 120 ≤ 400)
    (hd : ro + 32 ≤ io ∨ io + 120 ≤ ro) {k : Nat} (hk : k ≤ N tab)
    (hit : FmAt d.dmem (reg d .rsi) T cp (tab.length / 128) c k) : NextPre T cp tab c k d := by
  have hn := hpre.nums
  have hkd : ∀ p, (m0.dmem.get? p).isSome → ¬ σ.own p → (d.dmem.get? p).isSome := fun _ h h' ↦ hrun.mapped h h'
  have hS := hpre.hS
  have h0 := hn.r0
  have htop := hn.top
  have hfb := fb_toNat hn
  have hrdi : (reg d .rdi).toNat = (rspOf m0).toNat - 400 + ro := by
    rw [hro, fb_add hn (by omega)]
  have hrsi : (reg d .rsi).toNat = (rspOf m0).toNat - 400 + io := by
    rw [hio, fb_add hn (by omega)]
  have hsp : (rspOf d - 8#64).toNat = (rspOf m0).toNat - 400 - 8 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_sub_of_le (by rw [hr, hfb]; omega), hr, hfb]
  have keep : ∀ {a : BitVec 64} {n : Nat}, Area S σ m0 a n → Apart (reg m0 .rdi) 24 a n →
      ∀ i < n, d.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun hA ho _ hi ↦ Run.keep hpre hrun hA ho hi
  have hlen := hn.t
  refine ⟨hit, hk, fun i hi ↦ ?_, hpre.t0, hpre.tLt, ?_, ?_, hpre.table16, ?_, ?_, ?_⟩
  · refine ProverX64V3Clmul.KeccakGkr.SlotWeights.EAt.of_agree (hpre.entries i hi) fun t ht ↦ ?_
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact keep hpre.tabA hn.ot _ (by omega)
  · refine ProverX64V3Clmul.KeccakGkr.SlotWeights.EAt.of_agree hpre.cAt fun t ht ↦ ?_
    exact keep hpre.cA hn.oc _ ht
  · exact hpre.table.of_agree fun i hi ↦ keep hpre.tableA hn.ob _ hi
  · refine ⟨by rw [hr, hfb]; omega, by rw [hr, hfb]; omega, ?_⟩
    rw [show rspOf d - BitVec.ofNat 64 8 = rspOf d - 8#64 from rfl]
    exact stack_mapped hpre hkd (by rw [hsp]; omega) (by rw [hsp]; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨stack_mapped hpre hkd (by rw [hrdi]; omega) (by rw [hrdi]; omega), by unfold NoWrap; omega⟩,
      ⟨stack_mapped hpre hkd (by rw [hrsi]; omega) (by rw [hrsi]; omega), by unfold NoWrap; omega⟩,
      ⟨stack_mapped hpre hkd (by rw [hsp]; omega) (by rw [hsp]; omega), by unfold NoWrap; omega⟩,
      ⟨fun i hi ↦ hkd _ (hpre.tabA.1 i hi) (hpre.tabA.2.2.2.2 i hi), hpre.tabA.2.1⟩, ⟨fun i hi ↦ hkd _ (hpre.cA.1 i hi) (hpre.cA.2.2.2.2 i hi), hpre.cA.2.1⟩,
      ⟨fun i hi ↦ hkd _ (hpre.tableA.1 i hi) (hpre.tableA.2.2.2.2 i hi), hpre.tableA.2.1⟩⟩
  · have ht := hn.t; have hc := hn.c; have hb := hn.b
    have htc := hn.tc; have htb := hn.tb; have hcb := hn.cb
    unfold Apart at htc htb hcb
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, Apart, hrdi, hrsi, hsp, false_implies, implies_true]
    omega

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
