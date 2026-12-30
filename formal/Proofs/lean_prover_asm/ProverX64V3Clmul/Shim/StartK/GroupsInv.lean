module

public import ProverX64V3Clmul.Shim.StartK.HintFrames
public import ProverX64V3Clmul.Shim.StartK.Kit
public import ProverX64V3Clmul.Shim.StartK.RunCount
public import Common.ByteArray

/-!
# `start`'s phase F: what its inner cuts hold

Phase F (`group` to `vwOp` or `errMap`, `Shim/StartK/GroupsCuts.lean`) inserts each `pc`'s run of
hint records into the hint map. At its cuts:

- `lo g`: the ghosts below `60`, which every cut of the phase keeps (its own ghosts are `60` to
  `99`); a walk's edge whose substitution touches only ghosts from `60` keeps them (`gOf_lo`);
- `FCore`: what the phase keeps throughout: `SBase` with the names', the instructions' and the hint
  map's blocks and the cut's own (`more`); the names, the instructions, the streams' words; the map
  holding the entries `m` so far with room for `lists` more (`MapRoom`); the arm sizes left
  (`ArmsAt`);
- `RecsAt`: the hint records left, the input's from the `i`th, the first at `p`; their `pc`s
  checked (`checkPcs`, `lists` runs), each above the map's;
- the cuts' facts: `PHead4` (`.LBB19_83`, the head of the lists' loop), `PTw` (`.LBB19_84`, the
  run's count: `rbp ≤ rbx`, `rdx = 88 rbp`, `rcx = 88 rbx`, RAX the records left by `run_all`),
  `PVw4` (after `vec_with::<RHint>`).

The records' words: `rec_word` reads a record's `pc` from the input's hint area (`InputWith`), its
bytes as at the entry (`SBase`); `rec_bytes` gives its 88 bytes' facts (`recFresh`, a new region).
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)

@[expose] public section

/-! ## The ghosts phases F and G share -/

/-- The ghosts below `60`, `0` from `60`. -/
def lo (g : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j < 60 then g j else 0

theorem lo_lt {g : Nat → BitVec 64} {j : Nat} (h : j < 60) : lo g j = g j := by
  unfold lo
  simp [h]

theorem lo_congr {g g' : Nat → BitVec 64} (h : ∀ j < 60, g' j = g j) : lo g' = lo g := by
  funext j
  unfold lo
  split
  · exact h j ‹_›
  · rfl

theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, j ≠ q.1) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨k, v⟩ := q
    have hk : j ≠ k := h (k, v) List.mem_cons_self
    simp only [List.lookup, beq_false_of_ne hk]
    exact ih fun q' h' ↦ h q' (List.mem_cons_of_mem _ h')

/-- A substitution of ghosts from `60` leaves the others. -/
theorem sv_lo {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ decide (60 ≤ q.1)) = true) {j : Nat}
    (hj : j < 60) : sv σ j = .var j := by
  unfold sv
  rw [lookup_none fun q hq ↦ by
    have := List.all_eq_true.mp hσ q hq
    simp only [decide_eq_true_eq] at this
    omega]
  rfl

/-- **An edge's ghosts below `60`**, its substitution of ghosts from `60`. -/
theorem gOf_lo [Kraken.Labels] {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ decide (60 ≤ q.1)) = true)
    {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g) : lo (gOf σ env) = lo g :=
  lo_congr fun j hj ↦ by
    show (sv σ j).eval env = g j
    rw [sv_lo hσ hj, ← henv]
    rfl

/-! ## What the phase keeps -/

section
variable [Kraken.Labels]

/-- The streams' words (ghosts `36` to `41`), the first six of `AreasW`. -/
def StreamsW (c : SC) (g : Nat → BitVec 64) : Prop :=
  (g 36).toNat = areaPtr c.pS c.A.streams.length 8 ∧ (g 37).toNat = c.A.streams.length ∧
    (g 38).toNat = areaPtr c.pE c.A.entries.length 8 ∧ (g 39).toNat = c.A.entries.length ∧
    (g 40).toNat = areaPtr c.pV c.A.values.length 8 ∧ (g 41).toNat = c.A.values.length

/-- **The empty singleton's control bytes are the static group** `HashMap::new` copies: a table of
mask `0` at `a` points at `emptyGroupLabel`, whose 16 bytes no callee writes. -/
def CtrlStatic (d : DataMem) (a : BitVec 64) : Prop :=
  fieldOf d a 1 = 0 → fieldOf d a 0 = (Kraken.label! emptyGroupLabel).toBitVec.toNat

/-- **The hint map at `a` holds the entries `m`, with room for `k` more**: `MapHolds`, and `k`
buckets to grow into (`growth_left`, the header's word `2`); the empty singleton's control bytes
the static group (`CtrlStatic`). -/
def MapRoom (c : SC) (d : DataMem) (a : BitVec 64) (m : List (Nat × List RHint)) (k : Nat) : Prop :=
  MapHolds c d a m ∧ k ≤ fieldOf d a 2 ∧ CtrlStatic d a

/-- **The arm sizes left** `arms`: the input's from the `j`th, their count (ghost `43`) and their
pointer (ghost `42`), `8 j` past the area's (modulo `2 ^ 64`, as `decode_hint` advances it). -/
def ArmsAt (c : SC) (g : Nat → BitVec 64) (arms : List Nat) : Prop :=
  (g 43).toNat = arms.length ∧ ∃ j ≤ c.A.armSizes.length, arms = c.A.armSizes.drop j ∧
    (g 42).toNat = (areaPtr c.pA c.A.armSizes.length 8 + 8 * j) % 2 ^ 64

/-- **Phase F's shared facts**, over the ghosts below `60` (`lo`): `SBase` with the names', the
instructions' and the hint map's blocks and `more`; the names `names`, the instructions `prog`,
the streams' words; the map holding `m` with room for `lists` more; the arm sizes left `arms`. -/
structure FCore (c : SC) (g : Nat → BitVec 64) (d : MachineData) (names : List String)
    (prog : List Op) (m : List (Nat × List RHint)) (lists : Nat) (arms : List Nat)
    (more : List HeapBlock) : Prop where
  base : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++ more) d
  names : NamesVec c d.dmem g names
  ops : OpsVec d.dmem g prog
  streams : StreamsW c g
  map : MapRoom c d.dmem c.mapA m lists
  arms : ArmsAt c g arms

/-- `FCore` in a state with the same data memory, `SBase` there. -/
theorem FCore.of_dmem {c : SC} {g : Nat → BitVec 64} {d d' : MachineData} {names : List String}
    {prog : List Op} {m : List (Nat × List RHint)} {lists : Nat} {arms : List Nat}
    {more : List HeapBlock} (h : FCore c g d names prog m lists arms more) (he : d'.dmem = d.dmem)
    (hb : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++ more) d') :
    FCore c g d' names prog m lists arms more := by
  obtain ⟨-, hn, ho, hs, hm, ha⟩ := h
  rw [← he] at hn ho hm hb
  exact ⟨hb, hn, ho, hs, hm, ha⟩

/-- A map with room for an entry is not the empty singleton: its mask is not `0`. -/
theorem MapRoom.mask_ne {c : SC} {d : DataMem} {a : BitVec 64} {m : List (Nat × List RHint)}
    {k : Nat} (h : MapRoom c d a m k) (hk : 1 ≤ k) : fieldOf d a 1 ≠ 0 := by
  obtain ⟨⟨ctrl, t, mp, hraw, hrep, -⟩, hg, -⟩ := h
  have hc1 : fieldOf d a 1 = t.mask := hraw.mask.2
  have hc2 : fieldOf d a 2 = t.growth := hraw.growth.2
  intro h0
  rw [hc1] at h0
  have := (hrep.empty h0).2.1
  omega

/-- **`FCore` in other memory**: memory that agrees on the blocks `start` owns, on the input's
areas and on the hint map's header, `SBase` there; for the empty singleton, on its static control
bytes. -/
theorem FCore.frame0 {c : SC} {g : Nat → BitVec 64} {d d' : MachineData} {names : List String}
    {prog : List Op} {m : List (Nat × List RHint)} {lists : Nat} {arms : List Nat}
    {more more' : List HeapBlock} (hF : FCore c g d names prog m lists arms more)
    (hstat : fieldOf d.dmem c.mapA 1 = 0 →
      AgreeAt d.dmem d'.dmem (BitVec.ofNat 64 (fieldOf d.dmem c.mapA 0)) 16)
    (hblk : Agree d.dmem d'.dmem (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA))
    (hhdr : AgreeAt d.dmem d'.dmem c.mapA 48)
    (hb : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++ more') d') :
    FCore c g d' names prog m lists arms more' ∧
      hintsBlocks d'.dmem c.mapA = hintsBlocks d.dmem c.mapA := by
  obtain ⟨hb0, hN, hO, hS, ⟨hM, hgr, hcs⟩, hA⟩ := hF
  have hR : ∀ a, c.R a → (c.m0.dmem.get? a).isSome → d'.dmem.get? a = d.dmem.get? a :=
    fun a hr hm ↦ (hb.2.2.1 a hr hm).trans (hb0.2.2.1 a hr hm).symm
  obtain ⟨hM', hbeq⟩ := MapHolds.frame hM hhdr
    hstat
    (fun b hb i hi ↦ hblk b (List.mem_append_right _ hb) i hi)
  have hnb : ∀ b ∈ nameOpBlocks g, AgreeAt d.dmem d'.dmem b.1 b.2 := fun b hb i hi ↦
    hblk b (List.mem_append_left _ hb) i hi
  refine ⟨⟨by rw [hbeq]; exact hb, ?_, ?_, hS, ⟨hM', by rw [hhdr.field (k := 2) (by omega)]; exact hgr,
    fun h0 ↦ by
      rw [hhdr.field (k := 0) (by omega)]
      exact hcs (by rw [← hhdr.field (k := 1) (by omega)]; exact h0)⟩, hA⟩, hbeq⟩
  · obtain ⟨h32, h30, hle, hcap, hNA, hNR⟩ := hN
    have hsl : AgreeAt d.dmem d'.dmem (g 31) (16 * names.length) := by
      by_cases hc : (g 30).toNat = 0
      · have : names.length = 0 := by omega
        rw [this]
        exact fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      · have hmem : (g 31, 16 * (g 30).toNat) ∈ nameOpBlocks g := by
          unfold nameOpBlocks vecBlock
          simp [hc]
        exact (hnb _ hmem).mono (by omega)
    have hf0 : ∀ j (hj : j < names.length),
        fieldOf d'.dmem (g 31 + BitVec.ofNat 64 (16 * j)) 0 =
          fieldOf d.dmem (g 31 + BitVec.ofNat 64 (16 * j)) 0 := fun j hj ↦
      (hsl.shift (o := 16 * j) (m := 16) (by omega)).field (by omega)
    refine ⟨h32, h30, hle, hcap, NamesAt.frame hNA hsl fun j hj i hi ↦ ?_, fun j hj i hi ↦ ?_⟩
    · have hx := hNR j hj i (by simpa [ByteArray.length_toList] using hi)
      exact hR _ hx.1 hx.2
    · rw [hf0 j hj]
      exact hNR j hj i hi
  · refine OpsVec.frame hO fun hc ↦ ?_
    have hmem : (BitVec.ofNat 64 (g 34).toNat, 48 * (g 33).toNat) ∈ nameOpBlocks g := by
      unfold nameOpBlocks vecBlock
      simp [hc]
    exact hnb _ hmem

/-- **`FCore` in other memory**, the map not the empty singleton (`1 ≤ lists`). -/
theorem FCore.frame {c : SC} {g : Nat → BitVec 64} {d d' : MachineData} {names : List String}
    {prog : List Op} {m : List (Nat × List RHint)} {lists : Nat} {arms : List Nat}
    {more more' : List HeapBlock} (hF : FCore c g d names prog m lists arms more) (h1 : 1 ≤ lists)
    (hblk : Agree d.dmem d'.dmem (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA))
    (hhdr : AgreeAt d.dmem d'.dmem c.mapA 48)
    (hb : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++ more') d') :
    FCore c g d' names prog m lists arms more' ∧
      hintsBlocks d'.dmem c.mapA = hintsBlocks d.dmem c.mapA :=
  hF.frame0 (fun h0 ↦ absurd h0 (MapRoom.mask_ne hF.map h1)) hblk hhdr hb

/-- **The hint records left** `rest`: the input's from the `i`th, the first at `p`; their `pc`s
checked (`checkPcs`, `lists` runs); each above the `pc`s of the map's entries `m`; the program
shorter than `2 ^ 32` (the map's keys are `u32`). -/
def RecsAt (c : SC) (prog : List Op) (m : List (Nat × List RHint)) (p : BitVec 64)
    (rest : List (List Nat)) (lists : Nat) : Prop :=
  (∃ i, rest = c.A.hints.drop i ∧ p = BitVec.ofNat 64 (c.pH + 88 * i)) ∧
    checkPcs prog.length rest none 0 [] = .ok (lists, []) ∧ (∀ e ∈ m, ∀ r ∈ rest, e.1 < r.getD 0 0) ∧
    prog.length < 2 ^ 32

/-- `checkPcs`' count of lists only grows. -/
theorem checkPcs_ge (len : Nat) : ∀ (recs : List (List Nat)) (last : Option Nat) (acc : Nat)
    (o : List Bool) (n : Nat) (o' : List Bool), checkPcs len recs last acc o = .ok (n, o') → acc ≤ n
  | [], _, acc, o, n, o', h => by
    simp only [checkPcs] at h
    cases h
    exact Nat.le_refl _
  | r :: rs, last, acc, o, n, o', h => by
    simp only [checkPcs] at h
    split at h
    · cases h
    · have := checkPcs_ge len rs _ _ _ n o' h
      omega

/-- Records left make a list left. -/
theorem RecsAt.lists_pos {c : SC} {prog : List Op} {m : List (Nat × List RHint)} {p : BitVec 64}
    {rest : List (List Nat)} {lists : Nat} (h : RecsAt c prog m p rest lists) (hne : rest ≠ []) :
    1 ≤ lists := by
  obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h2 := h.2.1
  simp only [checkPcs] at h2
  split at h2
  · cases h2
  · have := checkPcs_ge prog.length rs _ _ _ lists [] h2
    simp at this
    omega

/-- A record's `pc`, its word `0`. -/
abbrev pcOf (r : List Nat) : Nat := r.getD 0 0

/-! ## The cuts' facts -/

/-- **At `head4`** (`.LBB19_83`): for some oracle prefix `o`, `start` leads to the lists' loop on
the map `m`, the records `rest` and the sizes `arms`; RBX (ghost `60`) the records left, none
done, R12 (ghost `61`) the first. -/
def PHead4 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (m : List (Nat × List RHint))
    (lists : Nat) (arms : List Nat) (rest : List (List Nat)),
    Leads (start c.hd c.ct) o (hintsAt names m rest arms >>= restF c.hd c.ct names prog) ∧
    FCore c (lo g) d names prog m lists arms [] ∧ RecsAt c prog m (g 61) rest lists ∧
    rest ≠ [] ∧ (g 60).toNat = rest.length

/-- **At `tw`** (`.LBB19_84`, the run's count): as `head4`, R13 (ghost `62`) the first record's
`pc`, RCX (`63`) `88 n` for the `n` records left, RAX (`64`) `n` (`run_all`), RBP (`66`) the
records `j < n` matched so far, each at the first's `pc`, RDX (`65`) `88 j`. -/
def PTw (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (m : List (Nat × List RHint))
    (lists : Nat) (arms : List Nat) (rest : List (List Nat)),
    Leads (start c.hd c.ct) o (hintsAt names m rest arms >>= restF c.hd c.ct names prog) ∧
    FCore c (lo g) d names prog m lists arms [] ∧ RecsAt c prog m (g 61) rest lists ∧
    rest ≠ [] ∧ (g 60).toNat = rest.length ∧ g 62 = BitVec.ofNat 64 (pcOf (rest.getD 0 [])) ∧
    g 63 = BitVec.ofNat 64 (88 * rest.length) ∧ g 64 = g 60 ∧ (g 66).toNat < rest.length ∧
    g 65 = BitVec.ofNat 64 (88 * (g 66).toNat) ∧
    ∀ j < (g 66).toNat, pcOf (rest.getD j []) = pcOf (rest.getD 0 [])

/-- **After `vec_with::<RHint>`** (365): RBP (ghost `68`) the run's count `runLen rest`, RBX
(`60`) the records past it, R13 (`62`) its `pc`; the result's words at `16(%rsp)` (`69` to `71`):
`ALLOC_FAILED` (the capacity word all ones, the status's bytes `4, 0, 0, 0` at `24(%rsp)`) and `start` failing so; or
the run's `Vec` (capacity the count, a new block of `40` bytes each, length `0`, owned) and `start`
leading to the run's records (`listAt`). -/
def PVw4 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (o : List Bool) (names : List String) (prog : List Op) (m : List (Nat × List RHint))
    (lists : Nat) (arms : List Nat) (rest : List (List Nat)),
    RecsAt c prog m (g 61) rest lists ∧ rest ≠ [] ∧ (g 68).toNat = runLen rest ∧
    (g 60).toNat = rest.length - runLen rest ∧ g 62 = BitVec.ofNat 64 (pcOf (rest.getD 0 [])) ∧
    ((g 69 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
        BytesAt d.dmem (c.base + BitVec.ofNat 64 24 + 8#64) [4, 0, 0, 0] ∧
        Leads (start c.hd c.ct) o (fail allocFailed) ∧ FCore c (lo g) d names prog m lists arms []) ∨
      (g 69 = g 68 ∧ g 71 = 0#64 ∧ g 70 ≠ 0#64 ∧ (g 70).toNat % 8 = 0 ∧
        40 * (g 68).toNat + 8 ≤ 2 ^ 63 ∧
        Leads (start c.hd c.ct) o (listAt names m (pcOf (rest.getD 0 [])) []
          (rest.take (runLen rest)) (rest.drop (runLen rest)) arms >>= restF c.hd c.ct names prog) ∧
        FCore c (lo g) d names prog m lists arms [(g 70, 40 * (g 68).toNat)]))

end

/-! ## The hint records' words -/

/-- Every hint record is `11` words (`HintRec`). -/
theorem hints_len {c : SC} (h : InputWith c) : ∀ r ∈ c.A.hints, r.length = 11 := by
  obtain ⟨⟨-, ⟨hs, -, -, ⟨hl, hall⟩, -⟩, -⟩, -⟩ := h
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨p, -, hp, -, he⟩ := hall k hk (by rw [← hl]; exact hk)
  rw [he]
  simp [zeros]
  omega

/-- A word of a list of `11`-word records, flattened. -/
theorem flatten_get {L : List (List Nat)} (hL : ∀ r ∈ L, r.length = 11) :
    ∀ {a b : Nat}, a < L.length → b < 11 →
      L.flatten.getD (11 * a + b) 0 = (L.getD a []).getD b 0 := by
  induction L with
  | nil => intro a b ha; simp at ha
  | cons r L ih =>
    intro a b ha hb
    have hr : r.length = 11 := hL r List.mem_cons_self
    rw [List.flatten_cons]
    cases a with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
    | succ a =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hr,
        show 11 * (a + 1) + b - 11 = 11 * a + b by omega, ← List.getD_eq_getElem?_getD,
        ih (fun r' hr' ↦ hL r' (List.mem_cons_of_mem _ hr')) (by simpa using ha) hb]
      rfl

end

end ProverX64V3Clmul.Shim.StartK
