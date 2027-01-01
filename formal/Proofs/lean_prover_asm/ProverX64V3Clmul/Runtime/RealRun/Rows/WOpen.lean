module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.WCuts

/-!
# The opening before the recursive prover on a record, against the specification's model

C10.01 to C10.04 (`AssembleActualClaims`, `OpeningEntry`, `PreparedRingSwitch`, `BatchAndBasis`) on one run: the call of `pcs::open`, its call of the opening, directive 1627 after the ring switch, and the call
of the recursive prover. Compared are the claims with the out-of-domain claim last, the levels, the sixteen challenges' sponge and coordinate weights, the ring claim's state, and at the last call the sponge after the
batching challenge and the weight that the basis in memory stands for: it is the specification's `basisTableA` of all the claims. As in `WCuts`, these are conclusions.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverX64V3Clmul.Runtime.RealRun.Rows.W3
open ProverAsm.Statement.Commit (off)

@[expose] public section

/-- A `StackClaim` in memory: offset, point, value. -/
def claimAtOf (s : Stop) (a : BitVec 64) : Nat × List E × E := (wAt s a 24, esOf s (vecPtr s a) (vLen s a), claimValue s a)

/-- A layout whose column `c` is placed at `offset` with `vars` variables. -/
def layoutAt (μ c offset vars : Nat) : Layout where
  logMemory := 0
  logBytecode := 0
  bytecode := []
  push := []
  pull := []
  count := []
  placements := List.replicate c none ++ [some ⟨vars, offset⟩]
  stackLog := μ
  stackLanes := 1
  tableLogHeights := []

/-- The cuts before the recursive prover. -/
def openCutsOf (at_ : String → Stop) : List (String × Cmp) :=
  let p := at_ "pcs"; let o := at_ "open"; let r := at_ "ring"; let e := at_ "entry"
  let μ := wAt p (p.reg .rsi) 224; let ps := p.reg .rdi
  let given := (List.range (p.reg .r8).toNat).map fun i ↦ claimAtOf p (claimAddr (p.reg .rcx) i)
  let all := given ++ [claimAtOf p (off (p.reg .rsi) 168) |> fun c ↦ (0, c.2.1, (esOf p (off (p.reg .rsi) 200) 1).headD 0)]
  let levels := levelsOf o (o.reg .r8)
  let ring := pAt o (o.reg .rsp) 16; let c := vecPtr o ring
  let point := esOf o (vecPtr o c) (vLen o c); let slices := esOf o (vecPtr o (c + 24#64)) (vLen o (c + 24#64))
  let ofr := fun (n : Nat) ↦ o.reg .rsp - 18056#64 + BitVec.ofNat 64 n
  let (ch, sp16) := ProverAsm.Statement.Commit.X64.sampledN (fsOf o ps) 16
  let (batch, sp17) := ProverAsm.Statement.Transcript.sampled sp16
  let at16 := fun (s : Stop) (sp : Sponge) ↦ fsAtB s ps && duplexInput (fsOf s ps) == duplexInput sp && (fsOf s ps).pending.length == sp.pending.length && decide ((fsOf s ps).ground = sp.ground)
  let same := fun (s : Stop) ↦ (psOf s ps).map (·.proof) == (psOf p ps).map (·.proof) && (psOf s ps).map (·.openings) == (psOf p ps).map (·.openings)
  let st := vecPtr r (ofr 232)
  let f := ch.take ringMapWidth; let g := ch.drop ringMapWidth
  let descs := ClaimDesc.ring (layoutAt μ qkeccak (wAt o ring 24) point.length) (ringTarget slices f g) point f g ::
    all.map fun (of, pt, v) ↦ ClaimDesc.column (layoutAt μ 0 of pt.length) ⟨0, pt, v⟩
  [("C10.01, C10.02, the opening's entry",
      [("rsp", o.reg .rsp == p.reg .rsp - 352#64), ("df", dfB o), ("state", o.reg .rdi == ps && at16 o (fsOf p ps) && same o), ("size", (o.reg .rsi).toNat == μ),
       ("levels", Whir.ladder μ (dataRho o (o.reg .rcx)) == some levels), ("stack", o.reg .rdx == p.reg .rdx), ("data", o.reg .rcx == p.reg .rsi), ("ring", ring == p.reg .r9),
       ("claims", wAt o (o.reg .rsp) 8 == all.length && (List.range all.length).map (fun i ↦ claimAtOf o (claimAddr (o.reg .r9) i)) == all)]),
   ("C10.03, directive 1627",
      [("rsp", r.reg .rsp == o.reg .rsp - 18056#64), ("df", dfB r), ("sponge", at16 r sp16 && same r), ("weights", esAtB r (ofr 5248) (ProverAsm.Statement.Whir.coordinateWeights ch)),
       ("state", vLen r (ofr 232) == 1 && vecHeldB r st point && esAtB r (off st 24) slices && heldB r st 1560)]),
   ("C10.04, the recursive prover's entry",
      [("rsp", e.reg .rsp == o.reg .rsp - 18064#64), ("df", dfB e), ("state", rcPs e == ps && at16 e sp17 && same e), ("size", rcMu e == μ), ("levels", levelsOf e (e.reg .rdi) == levels),
       ("stack", e.reg .rdx == o.reg .rdx && e.reg .r9 == o.reg .rcx), ("weight", rcWeight e == basisTableA μ (powers batch descs.length) descs)])]

def openCutIds : List String := ["pcs", "open", "ring", "entry"]

def openCutsPremise : Premise :=
  { name := "+ the memory is the model's before the recursive prover", stops := openCutIds
    check := fun c ↦ match openCutIds.filter fun i ↦ (c.stop i).isNone with
      | i :: is => (.notChecked s!"not recorded: {i :: is}", "")
      | [] =>
        let cuts := openCutsOf fun i ↦ (c.stop i).getD default
        let text := ", ".intercalate (cuts.map fun (n, cs) ↦ match cs.filter (!·.2) with
          | [] => s!"{n}: {cs.length} equal"
          | bad => s!"{n}: FAILS {bad.map (·.1)}")
        (verdictOf (cuts.all fun (_, cs) ↦ cs.all (·.2)) text, text) }

/-- C10.01 to C10.04 on one run. -/
def wopen : Row where
  id := "test:wopen"
  thm := "ProverAsm.Model.Whir.StackOpen.openBatchMixedWhirStacked_eq"
  traces := ["plain", "keccak"]
  stops := [atD "pcs" pcsOpenCode 0, atD "open" openCode 0, atD "ring" openCode 1627, atD "entry" recCode 0]
  premises := [openCutsPremise]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
