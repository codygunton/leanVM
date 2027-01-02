module

public import ProverAsm.Bus.X64.Balance.Decompose.Boundary
public import ProverAsm.Bus.X64.Balance.Decompose.Model
public import ProverAsm.Bus.X64.Balance.CutState
public import ProverAsm.Bus.X64.Balance.Quiet

/-!
# `prove_balance`'s decomposition: the sides loop's facts

`PSide s Q`, what every cut of side `s`'s pass has: the direction flag clear, the inputs kept, the stack
arguments' ghosts (`ArgsG`), the runtime at some `σ`, the entry's data memory kept; the model's `(w, β, ζ)` from
the prefix (`DecModel`), the data the loop reads (`DecStatic`) and the blocks the drops free (`DecLive`); the sides
loop's first `s` passes run on the transcript (`sidesRun`) to the forms `fs` and the claims `cs`, the
`ProverState` holding the proof so far (`DecTranscript`); the blocks `L` handed out since the entry, the claims at
ghosts 34 to 36 within them (`ClaimsIn`), side `l < s`'s forms at ghost `78 + l` within them (`FormsIn`), side `l > s`'s
still `BusForm::new`'s (Part C1's `SideOk`); and the cut's own facts `Q` on `(w, β, ζ)`, `cs` and `L`.

`PDec s`, at the sides loop's head (`cD s`): side `s`'s forms still `BusForm::new`'s. `PBk s b`, at block `b` of
side `s` (`cBk s`): the blocks loop's facts (`BlkFacts`), its first `b` passes (`blocksRun`) in memory; `PH s b`, at
the loop's head after block `b` (`cH s`), its first `b + 1`.

`PDec.same`: the facts hold in any state with the same memory and direction flag.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier

@[expose] public section

/-- **`n` bytes from `p` within a block of `L`**, or none. -/
def InBlks (L : List (BitVec 64 × Nat)) (p : BitVec 64) (n : Nat) : Prop :=
  n = 0 ∨ ∃ x ∈ L, x.1.toNat ≤ p.toNat ∧ p.toNat + n ≤ x.1.toNat + x.2

/-- **The `ColumnClaim` at `a`** is `c`, its point's buffer within a block of `L`. -/
def ClaimIn (d : DataMem) (L : List (BitVec 64 × Nat)) (a : BitVec 64) (c : ColumnClaim) : Prop :=
  (∃ p, VecEAt d a p c.point ∧ InBlks L p (24 * c.point.length)) ∧ UsizeAt d (off a 24) c.column ∧
    BytesAt d (off a 32) c.value.toBytes

/-- **The claims' block**, at a nonzero capacity (ghost 34): the buffer (35), 56 bytes a claim. -/
def claimsW (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  if g 34 = 0 then [] else [(g 35, 56 * (g 34).toNat)]

/-- **The claims** `cs` in the `Vec` at ghosts 34 (capacity), 35 (buffer), 36 (length), the buffer within blocks
of `Lb`, the points' within blocks of `Lp`; the buffer dangling (`8`) at capacity `0`. -/
def ClaimsInP (d : DataMem) (Lb Lp : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (cs : List ColumnClaim) : Prop :=
  (g 36).toNat = cs.length ∧ cs.length ≤ (g 34).toNat ∧ InBlks Lb (g 35) (56 * cs.length) ∧
    (∀ i (h : i < cs.length), ClaimIn d Lp (off (g 35) (56 * i)) cs[i]) ∧ (g 34 = 0 → g 35 = BitVec.ofNat 64 8)

/-- **The claims** `cs`, the buffer and the points' within blocks of `L`. -/
abbrev ClaimsIn (d : DataMem) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (cs : List ColumnClaim) : Prop :=
  ClaimsInP d L L g cs

/-- **The claims on ghosts that agree at 34 to 36.** -/
theorem ClaimsInP.ghosts {d : DataMem} {Lb Lp : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64}
    {cs : List ColumnClaim} (h34 : g' 34 = g 34) (h35 : g' 35 = g 35) (h36 : g' 36 = g 36)
    (h : ClaimsInP d Lb Lp g cs) : ClaimsInP d Lb Lp g' cs := by
  unfold ClaimsInP at *
  rw [h34, h35, h36]
  exact h

/-- **The `BusForm` at `a`** is `f`, its coefficients' and its products' buffers within blocks of `L`, the coefficients' capacity their number. -/
def FormIn (d : DataMem) (L : List (BitVec 64 × Nat)) (a : BitVec 64) (f : BusForm) : Prop :=
  (∃ p, VecEAt d a p f.coeffs.toList ∧ InBlks L p (24 * f.coeffs.size)) ∧
    (∃ p, VecAt d (off a 24) p f.prods.length ∧ ProdsAt d p f.prods ∧ InBlks L p (40 * f.prods.length)) ∧
    BytesAt d (off a 48) f.constant.toBytes ∧ UsizeAt d a f.coeffs.size

/-- **A side's six forms** `fs` in the block `(b, 432)` of `L`, 72 bytes each. -/
def FormsIn (d : DataMem) (L : List (BitVec 64 × Nat)) (b : BitVec 64) (fs : Array BusForm) : Prop :=
  (b, 432) ∈ L ∧ fs.size = 6 ∧ ∀ t (h : t < fs.size), FormIn d L (off b (72 * t)) fs[t]

theorem InBlks.mono {L L' : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat} (h : InBlks L p n)
    (hL : ∀ x ∈ L, x ∈ L') : InBlks L' p n :=
  h.imp id fun ⟨x, hx, h1, h2⟩ => ⟨x, hL x hx, h1, h2⟩

/-- **The claims within more blocks.** -/
theorem ClaimsInP.mono {d : DataMem} {Lb Lp Lb' Lp' : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {cs : List ColumnClaim} (h : ClaimsInP d Lb Lp g cs) (hb : ∀ x ∈ Lb, x ∈ Lb') (hp : ∀ x ∈ Lp, x ∈ Lp') :
    ClaimsInP d Lb' Lp' g cs :=
  ⟨h.1, h.2.1, h.2.2.1.mono hb, fun i hi => have hc := h.2.2.2.1 i hi
    ⟨hc.1.imp fun _ hq => ⟨hq.1, hq.2.mono hp⟩, hc.2⟩, h.2.2.2.2⟩

theorem FormIn.busFormAt {d : DataMem} {L : List (BitVec 64 × Nat)} {a : BitVec 64} {f : BusForm}
    (h : FormIn d L a f) : BusFormAt d a f :=
  ⟨h.1.elim fun p hp => ⟨p, hp.1⟩, h.2.1.elim fun p hp => ⟨p, hp.1, hp.2.1⟩, h.2.2.1⟩

/-- **The jobs** `js` in the `Vec` at ghosts 82 (buffer), 83 (length), 84 (capacity): dangling (`8`) at capacity
`0`, else the block `jobsW`. -/
def JobsAt (d : DataMem) (g : Nat → BitVec 64) (js : List (Nat × Nat)) : Prop :=
  (g 83).toNat = js.length ∧ js.length ≤ (g 84).toNat ∧ (NoWrap (g 82) (16 * js.length) ∧ PairsAt d (g 82) js) ∧ (g 84 = 0 → g 82 = BitVec.ofNat 64 8)

/-- **The jobs' block**, at a nonzero capacity: the blocks the blocks loop writes. -/
def jobsW (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := if g 84 = 0 then [] else [(g 82, 16 * (g 84).toNat)]

theorem jobsW_ghosts {g g' : Nat → BitVec 64} (h82 : g' 82 = g 82) (h84 : g' 84 = g 84) : jobsW g' = jobsW g := by
  rw [jobsW, jobsW, h82, h84]

/-- No block written: the sides loop's head's. -/
def noW (_ : Nat → BitVec 64) : List (BitVec 64 × Nat) := []

/-- **The blocks `W` hold none of the bytes `DecStatic` reads**, nor the first byte of a block the drops free. -/
def WFree (a : BalanceArgs) (w zeta : List E) (g : Nat → BitVec 64) (W : List (BitVec 64 × Nat)) : Prop :=
  (∀ x ∈ staticRegs a w zeta g, ∀ i < x.2, ¬InBlk W (x.1 + BitVec.ofNat 64 i)) ∧ ∀ j ∈ liveGhosts, ¬InBlk W (g j)

theorem not_inBlk_nil {q : BitVec 64} : ¬InBlk [] q := fun ⟨_, hx, _⟩ => nomatch hx

theorem wFree_nil {a : BalanceArgs} {w zeta : List E} {g : Nat → BitVec 64} : WFree a w zeta g [] :=
  ⟨fun _ _ _ _ => not_inBlk_nil, fun _ _ => not_inBlk_nil⟩

/-- `WFree` of fewer bytes. -/
theorem WFree.mono {a : BalanceArgs} {w zeta : List E} {g : Nat → BitVec 64} {W W' : List (BitVec 64 × Nat)}
    (h : WFree a w zeta g W) (hW : ∀ p, InBlk W' p → InBlk W p) : WFree a w zeta g W' :=
  ⟨fun x hx i hi hb => h.1 x hx i hi (hW _ hb), fun j hj hb => h.2 j hj (hW _ hb)⟩

theorem not_inBlk_append {X Y : List (BitVec 64 × Nat)} {p : BitVec 64} (hX : ¬InBlk X p) (hY : ¬InBlk Y p) :
    ¬InBlk (X ++ Y) p := fun ⟨x, hx, h1, h2⟩ =>
  (List.mem_append.mp hx).elim (fun hx => hX ⟨x, hx, h1, h2⟩) fun hx => hY ⟨x, hx, h1, h2⟩

theorem claimsW_ghosts {g g' : Nat → BitVec 64} (h34 : g' 34 = g 34) (h35 : g' 35 = g 35) :
    claimsW g' = claimsW g := by
  rw [claimsW, claimsW, h34, h35]

/-- **A change of the transcript the script leaves**, on its run `(w, β, ζ)` and claims: the sponge and the bytes
after the script's (a scalar observed, or observed and sent, before the script's next step records it). -/
abbrev TrMod : Type := List E × E × List E → List ColumnClaim → Sponge × List UInt8 → Sponge × List UInt8

/-- **The script's transcript**: no scalar observed or sent past it. -/
abbrev noObs : TrMod := fun _ _ x => x

/-- The first two words of a `Vec` at `p`: the capacity and the buffer `b`. -/
def HdrAt (d : DataMem) (p : BitVec 64) (b : BitVec 64 × Nat) : Prop := UsizeAt d p b.2 ∧ UsizeAt d (off p 8) b.1.toNat

/-- The blocks of the claims' points, at `pts`. -/
def pointBlocks (pts : Nat → BitVec 64) (cs : List ColumnClaim) : List (BitVec 64 × Nat) :=
  (List.range cs.length).flatMap fun i => CutState.vb 24 (pts i, (cs.getD i default).point.length)

/-- The forms' blocks are 16-aligned, the claims' buffer 8-aligned. -/
def ExactAl (g : Nat → BitVec 64) : Prop := (∀ l < 3, (g (78 + l)).toNat % 16 = 0) ∧ (g 35).toNat % 8 = 0

/-- **The blocks `L` are those of the three sides' forms and of the claims' points, each once**, and the headers in memory name
them: each form's two `Vec`s, each claim's point, with their capacities. The buffers are aligned (`ExactAl`). -/
def Exact (d : DataMem) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (cs : List ColumnClaim) : Prop :=
  ∃ (Fs : Nat → CutState.FormBufs) (pts : Nat → BitVec 64), L.Perm (CutState.formBlocks Fs 3 ++ pointBlocks pts cs) ∧
    (∀ l < 3, (Fs l).buf = g (78 + l) ∧ ∀ t < 6, HdrAt d (off (g (78 + l)) (72 * t)) ((Fs l).coeffs t) ∧
      HdrAt d (off (g (78 + l)) (72 * t + 24)) ((Fs l).prods t)) ∧
    (∀ i < cs.length, HdrAt d (off (g 35) (56 * i)) (pts i, (cs.getD i default).point.length)) ∧ ExactAl g

/-- **What the pass keeps of the entry**: its data memory; its live blocks but the proof's; the hole; each new live block is in
memory of the runtime or not in use at the entry, or in the entry's proof block; the place of the function's result. -/
structure Since (a : BalanceArgs) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop where
  mem : KeptRel (rtRel (widen a σ0).own) m0.dmem d.dmem
  live : ∀ b ∈ σ0.live, b ∉ a.ps.proofBlock → b ∈ σ.live
  fresh : ProverAsm.Bus.X64.Balance.Fresh (widen a σ0) m0 σ d
  result : ∀ q, InRange (reg m0 .rdi) 120 q → d.dmem.get? q = m0.dmem.get? q

theorem Since.same {a : BalanceArgs} {σ0 σ : RtState} {m0 d d' : MachineData} (h : Since a σ0 m0 σ d) (hm : d'.dmem = d.dmem) :
    Since a σ0 m0 σ d' := ⟨hm ▸ h.mem, h.live, ⟨fun p h1 h2 => by rw [hm]; exact h.fresh.1 p h1 h2, h.fresh.2⟩, fun q hq => by rw [hm]; exact h.result q hq⟩

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (o : Origin)

/-- **`PSideG`'s facts with the runtime at `σ`**: the transcript the script `R` leaves on the model's `(w, β, ζ)`,
the `ProverState`'s sponge and bytes `O r cs` of the script's (`TrMod`, `noObs` for none); its claims
within the claims' blocks `C g` and the blocks `L`; the blocks `W g` written, `C g` and `L` apart; the transcript's
bytes none of `W g`'s, `C g`'s, `L`'s or the data's (`DecAvoid`), the data's none of `W g`'s, `C g`'s or `L`'s; `L` is
exactly the forms' and the points' blocks (`Exact`). The blocks
handed out since the entry count the entry's proof block among their sources (`widen`), which a `send` may free. -/
def PSideGIn (s : Nat) (R : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim))
    (C W : (Nat → BitVec 64) → List (BitVec 64 × Nat)) (O : TrMod)
    (Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop)
    (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtAt rt (widen a σ0) m0 σ d ∧ Since a σ0 m0 σ d ∧
    ∃ w beta zeta sp bytes, DecModel a o w beta zeta sp bytes ∧ DecStatic a (widen a σ0) m0 w beta zeta σ g d ∧
      DecLive a (widen a σ0) m0 σ g d ∧ ∃ fs cs sp' bytes' L,
        transcriptRun (R (w, beta, zeta)) sp = some ((fs, cs), sp', bytes') ∧
        DecTranscript a o S σ0 m0 (O (w, beta, zeta) cs (sp', bytes')).1 (bytes ++ (O (w, beta, zeta) cs (sp', bytes')).2)
          σ g d (fun p => InBlk (W g ++ C g ++ L) p ∨ DecAvoid a w zeta g p) ∧
        WFree a w zeta g (W g ++ C g ++ L) ∧
        Blocks (widen a σ0) m0 σ d (W g ++ C g ++ L) ∧ ClaimsInP d.dmem (C g ++ L) L g cs ∧
          (∀ l < s, FormsIn d.dmem L (g (78 + l)) (fs.getD l #[])) ∧
          ((∀ l, s < l → l < 3 → SideOk d.dmem L (g (78 + l))) ∧ Exact d.dmem L g cs) ∧ Q (w, beta, zeta) cs L g d

/-- **`PSide`'s facts with the runtime at `σ`**: the sides loop's first `s` passes run, the claims' block. -/
def PSideIn (s : Nat) (W : (Nat → BitVec 64) → List (BitVec 64 × Nat))
    (Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop)
    (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PSideGIn rt S σ0 m0 a o s (fun r => sidesRun a r s) claimsW W noObs Q σ g d

/-- **What every cut of side `s`'s pass has**, the transcript the script `R` leaves, the sponge `O` of its, the
claims within the blocks `C g` and the ones the cut keeps, the blocks `W g` it may write and its own facts `Q`. -/
def PSideG (s : Nat) (R : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim))
    (C W : (Nat → BitVec 64) → List (BitVec 64 × Nat)) (O : TrMod)
    (Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ InputsKept a m0 d.dmem ∧ ArgsG g m0 ∧ ∃ σ, PSideGIn rt S σ0 m0 a o s R C W O Q σ g d

/-- **What every cut of the blocks loop of side `s`'s pass has**: `PSideG` after the sides loop's first `s` passes,
the claims' blocks the claims' block. -/
def PSide (s : Nat) (W : (Nat → BitVec 64) → List (BitVec 64 × Nat))
    (Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PSideG rt S σ0 m0 a o s (fun r => sidesRun a r s) claimsW W noObs Q g d

/-- **At the sides loop's head at side `s`** (`cD s`): side `s`'s forms, if a side, still `BusForm::new`'s. -/
def PDec (s : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a o s noW fun _ _ L g d => s < 3 → SideOk d.dmem L (g (78 + s))

/-- **The blocks loop's facts at block `b` of side `s`, the forms and the jobs `acc r cs`**: `b` a block (ghost 81),
its address (85) `b` blocks into the side's (57 + 7 s); `ζ`'s length the layout's `μ`; `owners[s]`' buffer and length
(88, 89), `b` within it, its entries in every memory that keeps the inputs, its buffer 8-aligned; `acc r cs` in
memory: side `s`'s forms at ghost `78 + s`, the jobs at ghosts 82 to 84. -/
def BlkFacts (s b : Nat) (acc : List E × E × List E → List ColumnClaim → Array BusForm × List (Nat × Nat))
    (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  b < (sideBlks a s).length ∧ (g 81).toNat = b ∧ g 85 = off (g (57 + 7 * s)) (40 * b) ∧
    r.2.2.length = (sideLay a s).mu ∧ (g 89).toNat = (sideOwners a s).length ∧ b < (sideOwners a s).length ∧
    (∀ d', InputsKept a m0 d' → ∀ i (h : i < (sideOwners a s).length),
      OptPairAt d' (off (g 88) (24 * i)) (sideOwners a s)[i]) ∧
    FormsIn d.dmem L (g (78 + s)) (acc r cs).1 ∧ JobsAt d.dmem g (acc r cs).2 ∧
    (g 88).toNat % 8 = 0

/-- **At block `b` of side `s`** (`cBk s`), its first `b` passes done. -/
def PBk (s b : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a o s jobsW (BlkFacts m0 a s b fun r cs => blocksRun a r s cs b)

/-- **At the blocks loop's head after block `b`** (`cH s`), its first `b + 1` passes done. -/
def PH (s b : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a o s jobsW (BlkFacts m0 a s b fun r cs => blocksRun a r s cs (b + 1))

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs} {o : Origin}

/-- **The facts in a state with the same memory and direction flag**: `PSide` reads nothing else, when its own
facts `Q` do not. -/
theorem PSideG.same {s : Nat} {R : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim)}
    {C W : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {O : TrMod}
    {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hQ : ∀ r cs L g (d d' : MachineData), d'.dmem = d.dmem → Q r cs L g d → Q r cs L g d')
    {g : Nat → BitVec 64} {d d' : MachineData} (h : PSideG rt S σ0 m0 a o s R C W O Q g d)
    (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : PSideG rt S σ0 m0 a o s R C W O Q g d' := by
  obtain ⟨h1, h2, h3, σ, hrt, h4, w, beta, zeta, sp, bytes, h5, h6, h7, fs, cs, sp', bytes', L, h8, h9, hW, h10,
    h11, h12, h13, hq⟩ := h
  obtain ⟨r, z, st, df, dm⟩ := d'
  obtain ⟨r0, z0, st0, df0, dm0⟩ := d
  simp only at hm hdf
  subst hm hdf
  exact ⟨h1, h2, h3, σ, hrt, h4.same rfl, w, beta, zeta, sp, bytes, h5, h6, h7, fs, cs, sp', bytes', L, h8, h9, hW, h10,
    h11, h12, h13, hQ _ _ _ _ ⟨r0, z0, st0, df, dm⟩ _ rfl hq⟩

/-- **The facts in a state with the same memory and direction flag**: `PDec` reads nothing else. -/
theorem PDec.same {s : Nat} {g : Nat → BitVec 64} {d d' : MachineData} (h : PDec rt S σ0 m0 a o s g d)
    (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : PDec rt S σ0 m0 a o s g d' := by
  exact PSideG.same (fun _ _ _ _ _ _ hd hq => by rw [hd]; exact hq) h hm hdf

end

end

end ProverAsm.Bus.X64.Balance.Decompose
