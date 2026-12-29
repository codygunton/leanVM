module

public import ProverAsm.Whir.X64.Ring.PrefixCuts
public import ProverAsm.Whir.X64.Ring.OpenPre
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Commit.X64.Keep.Start

/-!
# `open_batch_mixed_whir_stacked`'s prefix: the entry and the frame

At the function's entry `m0` the machine is at the cut `p0` (`pre_at`), entered with `fsz = pfsz = 18064`: region 0
from `18064` bytes below the entry's RSP to its return address, so that frame slot `o(%rsp)` after the prologue is
offset `o + 8`. The ghosts (`preG`): below 18 the fixed ones; 23 the point claims' count, 24 the `RingSwitchOpen`,
25 its claims' buffer (the ring claim), 26 its offset, 27 the ring claim's point's length, 28 and 29 the stack's
buffer and length, 30 the stack arguments' address.

The prefix calls nothing and writes only its frame. `Pfr` carries that exactly from cut to cut (`pfr_next`): at
`At2`'s frame a byte the entry did not map may change, but a walk writes only bytes of its regions, so `Pfr` holds
the entry's memory outside the `18056` bytes below the entry's RSP. From the ring switch's start `pE` with `Pfr`,
`frame_of_at` gives `OpenRingFrame`.

The fact `(rspOf m0).toNat + 24 ≤ 2 ^ 64` (the stack arguments do not wrap) is a hypothesis until `OpenPre` states it
(`drafts/c10-openpre-frame.diff`, with the operator).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Commit.X64.Keep (word_wordAt)
open ProverAsm.Bus.X64 (bytes_of_usizeAt wordAt_of_usizeAt)

@[expose] public section

/-! ## Bytes -/

theorem off_add (a : BitVec 64) (o i : Nat) : off a o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem usize_mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : Mapped d a 8 := fun i hi => by
  rw [bytes_of_usizeAt h i hi]; rfl

theorem mapped_append {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : Mapped d a n) (h' : Mapped d (off a n) n') :
    Mapped d a (n + n') := fun i hi => by
  by_cases hin : i < n
  · exact h i hin
  · have := h' (i - n) (by omega)
    rwa [off_add, show n + (i - n) = i by omega] at this

theorem vec_mapped {d : DataMem} {a p : BitVec 64} {len : Nat} (h : VecAt d a p len) : Mapped d a 24 := by
  obtain ⟨-, h0, h8, h16, -⟩ := h
  have h1 : Mapped d a 16 := mapped_append (usize_mapped h0) (usize_mapped h8)
  exact mapped_append h1 (usize_mapped h16)

/-- A word's bytes give its value. -/
theorem wordOf_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : wordOf d a 8 = x.toNat := by
  have hm : Mapped d a 8 := fun i hi => by rw [h i hi]; rfl
  rw [(word_wordAt hm).2, ProverAsm.Commit.X64.word_of_bytes h]

/-- A `usize` at `off a o`, byte by byte from `a`. -/
theorem usize_bytes {d : DataMem} {a : BitVec 64} {o n : Nat} (h : UsizeAt d (off a o) n) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 n) i) := fun i hi => by
  rw [← off_add]; exact bytes_of_usizeAt h i hi

/-- A pointer's `usize`, byte by byte from `a`. -/
theorem ptr_bytes {d : DataMem} {a p : BitVec 64} {o : Nat} (h : UsizeAt d (off a o) p.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 (o + i)) = some (byteOf p i) := fun i hi => by
  rw [usize_bytes h i hi, ofNat_toNat']

/-- A mapped word as a `usize`. -/
theorem usizeAt_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) : UsizeAt d a (wordOf d a 8) := by
  have h1 := ProverAsm.Bus.X64.usizeAt_of_bytes (d := d) (a := a) (x := word d a) fun i hi => get?_of_word hm hi
  rwa [← (word_wordAt hm).2] at h1

/-! ## The ghosts and the regions -/

/-- **The ghosts at the entry** `m0`: the fixed ones below 18, then the words `p0` names. -/
def preG (a : OpenArgs) (m0 : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m0 pfsz j else
  match j with
  | 23 => BitVec.ofNat 64 a.rest.length
  | 24 => a.ring
  | 25 => a.ringBufs.claims
  | 26 => BitVec.ofNat 64 (ringBlock a.μ a.layout)
  | 27 => BitVec.ofNat 64 a.point.length
  | 28 => a.stackBuf
  | 29 => BitVec.ofNat 64 a.stack.length
  | 30 => off (rspOf m0) 8
  | _ => 0

/-- The entry's regions: the frame, the stack arguments, the `RingSwitchOpen`, the ring claim, the stack's `Vec`. -/
def preRegions (a : OpenArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 18064, 18072), (off (rspOf m0) 8, 16), (a.ring, 32), (a.ringBufs.claims, 48),
    (reg m0 .rdx, 24)]

theorem p0_regions (a : OpenArgs) (m0 : MachineData) : p0.regions (preG a m0) = preRegions a m0 := rfl

theorem preG_low {a : OpenArgs} {m0 : MachineData} {j : Nat} (hj : j < 18) : preG a m0 j = fixedG m0 pfsz j :=
  if_pos hj

/-! ## The point claims -/

/-- **Claim `j`'s first 32 bytes are data memory**: its point's `Vec` and its offset. -/
theorem claim_mapped {d : DataMem} {a : BitVec 64} {ptrs : List (BitVec 64)} {cs : List StackPoint}
    (h : StackClaimsAt d a ptrs cs) {j : Nat} (hj : j < cs.length) :
    Mapped d (a + BitVec.ofNat 64 (56 * j)) 32 := by
  obtain ⟨-, hl, hc⟩ := h
  obtain ⟨⟨hv, -⟩, ho, -⟩ := hc j hj (by omega)
  exact mapped_append (n := 24) (vec_mapped hv) (usize_mapped ho)

/-- **The loop body's region 5**, claim `j`'s first 32 bytes at ghost 31, is new at the edge from the loop's head:
data memory, not wrapping, apart from the frame. -/
theorem fresh_claim [Kraken.Labels] {m0 d : MachineData} {g : Nat → BitVec 64} (hmap : Mapped d.dmem (g 31) 32)
    (hnw : NoWrap (g 31) 32) (hap : Apart (g 31) 32 (g 17) 18072) :
    Fresh2 m0 d (fun _ => False) pB g 5 := by
  have hlen : pB.toCut.rs.length = 6 := rfl
  intro r hr b n hb
  have hlt := regions_lt (B := pB.toCut) hb
  obtain rfl : r = 5 := by omega
  rw [show (pB.regions g)[5]? = some (g 31, 32) from rfl] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro => ?_, fun _ _ _ h => h, fun h => by cases h⟩
  have hro2 : r2 ∉ [1, 2, 3, 4, 5] := hro.resolve_left (by decide)
  have hlt2 := regions_lt (B := pB.toCut) hb2
  obtain rfl : r2 = 0 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hro2; omega
  rw [show (pB.regions g)[0]? = some (g 17, 18072) from rfl] at hb2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
  exact hap

/-! ## The frame -/

/-- **The prefix's frame facts at a cut**: the direction flag clear; memory the entry's outside the `18056` bytes
below the entry's RSP; ghost 25 the ring claim, ghost 30 the stack arguments. -/
def Pfr (a : OpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ SameOutside m0.dmem d.dmem (InRange (rspOf m0 - BitVec.ofNat 64 18056) 18056) ∧
    g 25 = a.ringBufs.claims ∧ g 30 = off (rspOf m0) 8

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

theorem base17P (hA : At2 k m0 18064 Out H A P g st) : g 17 = rspOf m0 - BitVec.ofNat 64 18064 := by
  rw [← hA.fixed.base]; exact (BitVec.add_sub_cancel _ _).symm

theorem region0P (hA : At2 k m0 18064 Out H A P g st) (h0 : A.rs[0]? = some (17, 18072)) (d : MachineData) :
    (A.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 18064, 18072) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, h0, Option.map_some, base17P hA]

/-- **A byte of ranges of region 0 from offset 8 to 18064 is a byte of the prefix's frame.** -/
theorem inLim_frame (hA : At2 k m0 18064 Out H A P g st) (h0 : A.rs[0]? = some (17, 18072))
    (hS : 18064 ≤ (rspOf m0).toNat) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 18064) {p : BitVec 64}
    (h : InLim (A.envAt k g d) lim p) : InRange (rspOf m0 - BitVec.ofNat 64 18056) 18056 p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hlo, hhi⟩ := hl q hq
  rw [hq0, region0P hA h0 d] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  rw [Fragment.sub_toNat hS] at h1 h2
  have hl := (rspOf m0).isLt
  rw [inRange_iff (by rw [Fragment.sub_toNat (by omega)]; omega), Fragment.sub_toNat (by omega)]
  omega

/-- **`Pfr` across a leaf** whose writes lie in the frame's bytes from offset 8 and whose ghosts keep 25 and 30. -/
theorem pfr_next {a : OpenArgs} (hA : At2 k m0 18064 Out H A P g st) (hP : Pfr a m0 g st.data)
    (h0 : A.rs[0]? = some (17, 18072)) (hS : 18064 ≤ (rspOf m0).toNat) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hw : writesWithin S [(0, 8, 18064)] = true)
    {σ : List (Nat × Sym)} (h25 : sv σ 25 = .var 25) (h30 : sv σ 30 = .var 30) :
    Pfr a m0 (gOf σ (A.envAt k g st.data)) st'.data := by
  refine ⟨hm.df.trans hP.1, (hP.2.1.trans (hm.sameOutside_within hA.wf hw)).mono fun p hp => ?_, ?_, ?_⟩
  · rcases hp with hp | hp
    · exact hp
    · exact inLim_frame hA h0 hS (fun q hq => by
        rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide, by decide⟩) hp
  · show (sv σ 25).eval _ = _
    rw [h25]
    exact hP.2.2.1
  · show (sv σ 30).eval _ = _
    rw [h30]
    exact hP.2.2.2

end

/-! ## The entry -/

section
variable [Host]

/-- **The function's entry is at `p0`**: from `OpenPre` with at least the frame's bytes of stack, at the function's
address, entered from `m0` with `fsz = 18064`, the ghosts `preG a m0`, no outer memory, any facts `P` that hold at
the entry. -/
theorem pre_at {rt : Runtime} {S0 : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches}
    {a : OpenArgs} {m0 : MachineData} {k : Nat} (h : OpenPre rt S0 σ T pool wp tb cell sc a m0)
    (hS : 18064 ≤ S0) (h24 : (rspOf m0).toNat + 24 ≤ 2 ^ 64)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (preG a m0) m0) :
    At2 k m0 pfsz (fun _ => False) (fun _ _ => False) p0 P (preG a m0) ⟨m0, Host.addrOf (k + p0.i)⟩ := by
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, hrdx, hVk, -, -, -, -, -, -, -, -, hlen, -, -, hring, hRing, -,
    -, -, -, -, hmA, -, -, -, ⟨hreg, -⟩, -, -⟩ := h
  obtain ⟨hS0, hr8, hstk⟩ := hRt.1
  have hrl := (rspOf m0).isLt
  have e0 : (rspOf m0 - BitVec.ofNat 64 S0).toNat = (rspOf m0).toNat - S0 := Fragment.sub_toNat hS0
  have ef : (rspOf m0 - BitVec.ofNat 64 18064).toNat = (rspOf m0).toNat - 18064 := Fragment.sub_toNat (by omega)
  have e8 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_addN (by omega)
  -- the arguments' regions
  have regOf : ∀ {r}, r ∈ a.regions → OffStack m0 S0 r.1 r.2 := fun hr =>
    (hreg r (List.mem_append_left _ (List.mem_append_left _ hr))).1
  have oRing : OffStack m0 S0 a.ring 32 := regOf (r := (a.ring, ringOpenBytes)) (by simp [OpenArgs.regions])
  have oCl : OffStack m0 S0 a.ringBufs.claims 48 :=
    regOf (r := (a.ringBufs.claims, ringClaimBytes)) (by simp [OpenArgs.regions])
  have oVec : OffStack m0 S0 a.stackVec 24 := regOf (r := (a.stackVec, 24)) (by simp [OpenArgs.regions])
  rw [← hrdx] at oVec hVk
  -- the words: the `RingSwitchOpen`'s, the ring claim's, the stack `Vec`'s
  obtain ⟨hvR, hR24, ⟨hvP, -⟩, ⟨hvS, -⟩⟩ := hRing
  have mR := vec_mapped hvR
  have mP := vec_mapped hvP
  have mS := vec_mapped hvS
  obtain ⟨-, -, hR8, hR16, -⟩ := hvR
  obtain ⟨-, -, -, hP16, -⟩ := hvP
  obtain ⟨hvV, -⟩ := hVk
  have mV := vec_mapped hvV
  obtain ⟨-, -, hV8, hV16, -⟩ := hvV
  -- the stack arguments' words
  have hm8 : Mapped m0.dmem (off (rspOf m0) 8) 8 := fun i hi => hmA i (by omega)
  have hm16 : Mapped m0.dmem (off (off (rspOf m0) 8) 8) 8 := fun i hi => by
    have := hmA (8 + i) (by omega)
    rwa [← off_add] at this
  have hA1 : UsizeAt m0.dmem (off (rspOf m0) 8) a.rest.length := by
    have := usizeAt_word hm8
    rwa [show wordOf m0.dmem (off (rspOf m0) 8) 8 = a.rest.length from hlen] at this
  have hA2 : UsizeAt m0.dmem (off (off (rspOf m0) 8) 8) a.ring.toNat := by
    have := usizeAt_word hm16
    have e : off (off (rspOf m0) 8) 8 = off (rspOf m0) (8 * 2) := by
      simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceMul]
    rw [e] at this ⊢
    rwa [show wordOf m0.dmem (off (rspOf m0) (8 * 2)) 8 = a.ring.toNat from hring] at this
  -- the regions
  have hcase : ∀ r b n, (preRegions a m0)[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 18064 ∧ n = 18072) ∨ (r = 1 ∧ b = off (rspOf m0) 8 ∧ n = 16) ∨
        (r = 2 ∧ b = a.ring ∧ n = 32) ∨ (r = 3 ∧ b = a.ringBufs.claims ∧ n = 48) ∨
        (r = 4 ∧ b = reg m0 .rdx ∧ n = 24) := by
    intro r b n hr
    match r, hr with
    | 0, hr => cases hr; exact .inl ⟨rfl, rfl, rfl⟩
    | 1, hr => cases hr; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | 2, hr => cases hr; exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
    | 3, hr => cases hr; exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
    | 4, hr => cases hr; exact .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))
    | _ + 5, hr => cases hr
  have hregs : (p0.envAt k (preG a m0) m0).regions = preRegions a m0 := rfl
  -- the frame's bytes are the entry's stack
  have mapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 18064) 18072 := fun i hi => by
    obtain ⟨j, hj, he⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S0)
      (a := rspOf m0 - BitVec.ofNat 64 18064 + BitVec.ofNat 64 i) (n := S0 + 8)
      (by rw [e0, toNat_addN (by rw [ef]; omega), ef]; omega)
      (by rw [e0, toNat_addN (by rw [ef]; omega), ef]; omega)
    rw [he]
    exact hstk j hj
  -- apart from the frame: an argument off the stack
  have apF : ∀ {b : BitVec 64} {n : Nat}, OffStack m0 S0 b n →
      (rspOf m0 - BitVec.ofNat 64 18064).toNat + 18072 ≤ b.toNat ∨ b.toNat + n ≤ (rspOf m0 - BitVec.ofNat 64 18064).toNat :=
    fun {b n} ho => by
      have h2 := ho.2
      unfold Apart at h2
      rw [e0] at h2
      rw [ef]
      omega
  have hwf : (p0.envAt k (preG a m0) m0).WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' hro hne hr hr' => ?_⟩
    · rw [hregs] at hr
      rcases hcase r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [ef]; omega
      · rw [e8]; omega
      · exact oRing.1
      · exact oCl.1
      · exact oVec.1
    · rw [hregs] at hr
      rcases hcase r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact mapF i hi
      · exact hmA i hi
      · exact mapped_append (n := 24) mR (usize_mapped hR24) i hi
      · exact mapped_append (n := 24) mP mS i hi
      · exact mV i hi
    · rw [hregs] at hr hr'
      have hro : r ∉ [1, 2, 3, 4] := hro
      rcases hcase r b n hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rcases hcase r' b' n' hr' with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · exact absurd rfl hne
        · left; rw [ef, e8]; omega
        · exact apF oRing
        · exact apF oCl
        · exact apF oVec
      all_goals exact absurd (by simp) hro
  have hfix : Fixed m0 pfsz (preG a m0) :=
    ⟨fun r => by
      rw [preG_low (by cases r <;> decide)]
      exact fixedG_reg m0 pfsz r, rfl, BitVec.sub_add_cancel _ _⟩
  have hb : preG a m0 17 + BitVec.ofNat 64 pfsz = rspOf m0 := hfix.base
  have hmapR : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    have := mapF (18064 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  have hptr : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := fun x => by
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_)
    (fun q hq => by simp [p0, Cut2.entry] at hq) (fun q hq => ?_)
    (fun q hq => by simp [p0, Cut2.entry, Cut.entry] at hq) (fun q hq => by simp [p0, Cut2.entry] at hq),
    Kept.refl _, SameOutside.refl _ _, fun _ _ _ _ _ _ _ h => h,
    fun r hr => (by rw [show p0.born = [] from rfl] at hr; cases hr), hP⟩
  · -- the registers: RSP the frame's top, RDX the stack's `Vec`, the others their values
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
    by_cases hr : r = .rsp
    · subst hr
      show rspOf m0 = (Sym.ptr 0 (pfsz : Int)).eval _
      rw [eval_ptr (sz := pfsz + 8) rfl pfsz, hb]
    · simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hr,
        Bool.false_eq_true, ite_false]
      split
      · rename_i j hj
        obtain ⟨n, hn⟩ := findVar_spec hj
        show m0.regs.get64 r = ((p0.regions (preG a m0))[j + 1]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
        rw [Cut.regions_get]
        simp only [p0, Cut2.entry, Cut.entry, List.getElem?_cons_succ, hn, Option.map_some, Option.getD_some]
        rw [hptr, preG_low (by cases r <;> decide)]
        exact (fixedG_reg m0 pfsz r).symm
      · show m0.regs.get64 r = preG a m0 r.idx
        rw [preG_low (by cases r <;> decide)]
        exact (fixedG_reg m0 pfsz r).symm
  · -- the words: the return address, then `pinW`
    simp only [p0, Cut2.entry, pinW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show m0.dmem.get? (preG a m0 17 + BitVec.ofNat 64 (pfsz + i)) = some (byteOf (preG a m0 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb, hfix.ret]
      exact get?_of_word hmapR hi
    · show m0.dmem.get? (off (rspOf m0) 8 + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (BitVec.ofNat 64 a.rest.length) i)
      rw [Nat.zero_add]
      exact bytes_of_usizeAt hA1 i hi
    · show m0.dmem.get? (off (rspOf m0) 8 + BitVec.ofNat 64 (8 + i)) = some (byteOf (a.ring + BitVec.ofInt 64 0) i)
      rw [hptr]
      exact ptr_bytes hA2 i hi
    · show m0.dmem.get? (a.ring + BitVec.ofNat 64 (8 + i)) =
        some (byteOf (a.ringBufs.claims + BitVec.ofInt 64 0) i)
      rw [hptr]
      exact ptr_bytes hR8 i hi
    · show m0.dmem.get? (a.ring + BitVec.ofNat 64 (16 + i)) = some (byteOf (BitVec.ofNat 64 1) i)
      exact usize_bytes hR16 i hi
    · show m0.dmem.get? (a.ring + BitVec.ofNat 64 (24 + i)) =
        some (byteOf (BitVec.ofNat 64 (ringBlock a.μ a.layout)) i)
      exact usize_bytes hR24 i hi
    · show m0.dmem.get? (a.ringBufs.claims + BitVec.ofNat 64 (16 + i)) =
        some (byteOf (BitVec.ofNat 64 a.point.length) i)
      exact usize_bytes hP16 i hi
    · show m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 (8 + i)) = some (byteOf a.stackBuf i)
      exact ptr_bytes hV8 i hi
    · show m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 (16 + i)) = some (byteOf (BitVec.ofNat 64 a.stack.length) i)
      exact usize_bytes hV16 i hi
  · -- the aliases: the stack arguments past the frame's top
    simp only [p0, pAl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show rspOf m0 - BitVec.ofNat 64 18064 + BitVec.ofInt 64 18072 = off (rspOf m0) 8 + BitVec.ofInt 64 0
      rw [hptr, show BitVec.ofInt 64 18072 = BitVec.ofNat 64 18064 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
        BitVec.sub_add_cancel]
      rfl
    · show rspOf m0 - BitVec.ofNat 64 18064 + BitVec.ofInt 64 18080 = off (rspOf m0) 8 + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 18080 = BitVec.ofNat 64 18064 + (BitVec.ofNat 64 8 + BitVec.ofNat 64 8) from rfl,
        ← BitVec.add_assoc, BitVec.sub_add_cancel, ← BitVec.add_assoc]
      rfl

end

/-! ## The ring switch's start -/

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {a : OpenArgs} {g : Nat → BitVec 64} {st : MachineState}

/-- **The prefix's frame facts at the ring switch's start**, from `pE` with `Pfr`, the `RingSwitchOpen` at the
entry's second stack argument and its claims' `Vec` of one claim. -/
theorem frame_of_at (hA : At2 k m0 pfsz Out H pE (Pfr a m0) g st) (hS : 18064 ≤ (rspOf m0).toNat)
    (hring : stackArg m0 2 = a.ring.toNat) (hv : VecAt m0.dmem a.ring a.ringBufs.claims 1) :
    OpenRingFrame m0 st.data := by
  obtain ⟨hdf, hso, h25, -⟩ := hA.p
  obtain ⟨-, -, h8, h16, -⟩ := hv
  have hb0 := region0P hA rfl st.data
  have hrl := (rspOf m0).isLt
  have ef : (rspOf m0 - BitVec.ofNat 64 18064).toNat = (rspOf m0).toNat - 18064 := Fragment.sub_toNat hS
  have hrsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 18056 := by
    rw [show rspOf st.data = _ from hA.m.regs .rsp (.ptr 0 8) rfl]
    show (pE.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_addN (by rw [ef]; omega), ef, Fragment.sub_toNat (by omega)]
    omega
  -- a word of the frame `pE` knows, at `o` above RSP
  have hword : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 18056 → (⟨0, o + 8, 8, v⟩ : Write) ∈ pE.words →
      frameWord st.data o = (v.eval (pE.envAt k g st.data)).toNat := fun {o v} ho hw => by
    unfold frameWord
    refine wordOf_of_bytes fun i hi => ?_
    have := hA.m.known _ hw i hi
    dsimp only at this
    rw [Env.base_eq hb0] at this
    have e : off (rspOf st.data) o + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 18064 + BitVec.ofNat 64 (o + 8 + i) := by
      rw [hrsp, off_add]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_addN (by rw [Fragment.sub_toNat (by omega)]; omega), toNat_addN (by rw [ef]; omega),
        Fragment.sub_toNat (by omega), ef]
      omega
    rw [e]
    exact this
  refine ⟨hrsp, by rw [hrsp]; exact hso, hA.kept, hdf, ?_, ?_, ?_⟩
  · rw [hword (o := 280) (v := .var 5) (by omega) (by simp [pE, pinW])]
    exact congrArg BitVec.toNat (hA.fixed.regs .rdi)
  · rw [hword (o := 104) (v := .ptr 3 0) (by omega) (by simp [pE, pinW]), hring, ofNat_toNat',
      (wordAt_of_usizeAt h8).2]
    show ((pE.envAt k g st.data).base 3 + BitVec.ofInt 64 0).toNat = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show (g 25).toNat = _
    rw [h25]
  · rw [show reg st.data .rbx = (Sym.lit 1).eval (pE.envAt k g st.data) from hA.m.regs .rbx (.lit 1) rfl,
      hring, ofNat_toNat', (wordAt_of_usizeAt h16).2]
    rfl

end

end

end ProverAsm.Whir.X64.Ring
