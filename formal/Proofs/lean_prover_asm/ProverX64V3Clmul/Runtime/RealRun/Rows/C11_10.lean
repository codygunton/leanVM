module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit

/-!
# C11.10

`Deployment.C11.Target.modelProve_eq_specProve_all`: from the premises on the model of the prover (the orchestration's callees, the plan, the executor's run, the layout and the Keccak build), the model's `prove` meets the specification's. The row has no stop: nothing in the theorem is a state of a run of the machine code.

The variables: none is read from a record; each is a term of the model (the callees `C₀`, the program, the input, the advice, the executor's run `t`, its witness `W`, the model's execution `exec`). Each premise is a statement on the model, so its check is `not checked` with that reason, and the row's answer is `nothing to run`:

- `Program : Type`: a term of the model
- `Trace : Type`: a term of the model
- `Block : Type`: a term of the model
- `C₀ : Callees (ModelTypes Program Trace Block)`: a term of the model
- `committed : Buf`: a term of the model
- `len : ℕ`: a term of the model
- `freshW : Buf`: a term of the model
- `freshR : Buf`: a term of the model
- `blk : Block → Block`: a term of the model
- `toBal : Block → Block`: a term of the model
- `stacked : Program → Array K`: a term of the model
- `leaves : Leaves`: a term of the model
- `mle : Array K → List E → E`: a term of the model
- `threads : ℕ`: a term of the model
- `nLanes : ℕ`: a term of the model
- `chunkOf : ℕ → ℕ`: a term of the model
- `m : Type → Type`: a term of the model
- `F : KeccakState → m KeccakState`: a term of the model
- `G : Type`: a term of the model
- `prog : LeanIsaProgram`: a term of the model
- `input : PublicInput`: a term of the model
- `adv : Advice`: a term of the model
- `Cx : Ctx`: a term of the model
- `names : Array String`: a term of the model
- `plan : Plan`: a term of the model
- `hints : List (String × List (List E))`: a term of the model
- `program : Program`: a term of the model
- `segThreads : ℕ`: a term of the model
- `t : Execution prog`: a term of the model
- `W : Witness`: a term of the model
- `ρ : ℕ`: a term of the model
- `exec : Execution (ModelTypes Program Trace Block)`: a term of the model
- `steps : ℕ`: a term of the model

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- c1:∃ stats, prove (withKeccakModels C₀ committed len freshW freshR) program hints (input.word0, input.word1) ρ = ok (proveScript (withKeccakModels C₀ committed len freshW
  freshR) ((withKeccakModels C₀ committed len freshW freshR).logBytecode program) program (witnessOfRun ( …
- c2:prove F prog input t ρ = do let s ← spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) runScript F (verifyExecution computedBytecodeValue (bytecodeWords prog)
  (publicInputDigest input)) (proveScript (withKeccakModel …
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC11_10 : Row where
  id := "C11.10"
  thm := "Deployment.C11.Target.modelProve_eq_specProve_all"
  work := ["C11.10"]
  stops := []
  premises := [
      -- `ModelsA` [plain]: ModelsA (withKeccakModels C₀ committed len freshW freshR) blk toBal stacked leaves mle threads nLanes chunkOf
        -- `ModelsA.blocks` [plain]: ∀ (b : Block), toBal (blk b) = blockBal b
        -- `ModelsA.layout` [plain]: (withKeccakModels C₀ committed len freshW freshR).layoutOf = layoutOfA blk
        -- `ModelsA.build` [plain]: BuildKeepsLayout (withKeccakModels C₀ committed len freshW freshR)
        -- `ModelsA.balance` [plain]: (withKeccakModels C₀ committed len freshW freshR).proveBalance = proveBalanceA toBal stacked leaves
        -- `ModelsA.table` [plain]: (withKeccakModels C₀ committed len freshW freshR).tableSumcheck = tableSumcheckA
        -- `ModelsA.commit` [plain]: (withKeccakModels C₀ committed len freshW freshR).whirCommit = whirCommitA
        -- `ModelsA.ood` [plain]: (withKeccakModels C₀ committed len freshW freshR).oodSample = oodSampleA mle✝
        -- `ModelsA.mle` [plain]: MleSpec mle✝
        -- `ModelsA.open_` [plain]: (withKeccakModels C₀ committed len freshW freshR).openBatch = openBatchA threads nLanes chunkOf
      .notChecked "ModelsA.blocks" "a statement on the model",
      .notChecked "ModelsA.layout" "a statement on the model",
      .notChecked "ModelsA.build" "a statement on the model",
      .notChecked "ModelsA.balance" "a statement on the model",
      .notChecked "ModelsA.table" "a statement on the model",
      .notChecked "ModelsA.commit" "a statement on the model",
      .notChecked "ModelsA.ood" "a statement on the model",
      .notChecked "ModelsA.mle" "a statement on the model",
      .notChecked "ModelsA.open_" "a statement on the model",
      -- `LawfulSharedGPowTable` [plain]: LawfulSharedGPowTable G
        -- `LawfulSharedGPowTable.pow_covers` [plain]: ∀ {t : G} {k : ℕ}, Inv t → covers t k = true → pow t k = g ^ k
        -- `LawfulSharedGPowTable.covers_growTo` [plain]: ∀ {t : G} {k : ℕ}, Inv t → k < maxIndex → covers (growTo t k) k = true
        -- `LawfulSharedGPowTable.covers_mono` [plain]: ∀ {t : G} {k k' : ℕ}, covers t k = true → k' ≤ k → covers t k' = true
        -- `LawfulSharedGPowTable.covers_lt` [plain]: ∀ {t : G} {k : ℕ}, Inv t → covers t k = true → k < maxIndex
        -- `LawfulSharedGPowTable.lookup_sound` [plain]: ∀ {t : G} {x : K} {k : ℕ}, Inv t → lookup t x = some k → g ^ k = x ∧ k < maxIndex
        -- `LawfulSharedGPowTable.find_iff` [plain]: ∀ {t : G} {x : K} {bound k : ℕ}, Inv t → bound ≤ maxIndex → (find t x bound = some k ↔ k < bound ∧ g ^ k = x)
      .notChecked "LawfulSharedGPowTable.pow_covers" "a statement on the model",
      .notChecked "LawfulSharedGPowTable.covers_growTo" "a statement on the model",
      .notChecked "LawfulSharedGPowTable.covers_mono" "a statement on the model",
      .notChecked "LawfulSharedGPowTable.covers_lt" "a statement on the model",
      .notChecked "LawfulSharedGPowTable.lookup_sound" "a statement on the model",
      .notChecked "LawfulSharedGPowTable.find_iff" "a statement on the model",
      -- `lt` [plain]: prog.logSize < 30
      .notChecked "lt" "a statement on the model",
      -- `of` [plain]: of prog adv = ok Cx
      .notChecked "of" "a statement on the model",
      -- `PlanRel` [plain]: PlanRel names plan Cx
        -- `PlanRel.size` [plain]: plan.prog.size = size
        -- `PlanRel.ops` [plain]: ∀ (i : ℕ) (h : i < plan.prog.size), OpRel plan.prog[i] ops[i]
        -- `PlanRel.hints` [plain]: ∀ pc < plan.prog.size, Forall₂ (fun hs h' => HintRel names✝ hs.1 hs.2 h') (plan.hintsAt pc) (hints[pc]?.getD [])
        -- `PlanRel.names` [plain]: names✝.toList.Nodup
      .notChecked "PlanRel.size" "a statement on the model",
      .notChecked "PlanRel.ops" "a statement on the model",
      .notChecked "PlanRel.hints" "a statement on the model",
      .notChecked "PlanRel.names" "a statement on the model",
      -- `StreamRel` [plain]: StreamRel names Cx plan.streams ∅
      .notChecked "StreamRel" "a statement on the model",
      -- `mainFrame` [plain]: plan.mainFrame = adv.mainFrame
      .notChecked "mainFrame" "a statement on the model",
      -- `Nodup` [plain]: (map (fun x => x.1) hints).Nodup
      .notChecked "Nodup" "a statement on the model",
      -- `SegExecutesAs` [plain]: SegExecutesAs C₀ G plan segThreads program hints (input.word0, input.word1)
      .notChecked "SegExecutesAs" "a statement on the model",
      -- `execute` [plain]: execute prog input adv = ok t
      .notChecked "execute" "a statement on the model",
      -- `witness?` [plain]: witness? prog input t = some W
      .notChecked "witness?" "a statement on the model",
      -- `le` [plain]: 1 ≤ ρ
      .notChecked "le" "a statement on the model",
      -- `le#2` [plain]: ρ ≤ 4
      .notChecked "le#2" "a statement on the model",
      -- `fst` [plain]: (executeWith program hints (input.word0, input.word1)).1 = ok exec
      .notChecked "fst" "a statement on the model",
      -- `LayoutFits` [plain]: LayoutFits (withKeccakModels C₀ committed len freshW freshR) program exec
      .notChecked "LayoutFits" "a statement on the model",
      -- `RunA` [plain]: RunA (withKeccakModels C₀ committed len freshW freshR) stacked leaves threads prog t W program exec (witnessOfRun (withKeccakModels C₀ committed
      --   len freshW freshR) program hints (input.word0, input.word1) exec) ρ
        -- `RunA.logBytecode` [plain]: (withKeccakModels C₀ committed len freshW freshR).logBytecode program = prog.logSize
        -- `RunA.logMem` [plain]: (withKeccakModels C₀ committed len freshW freshR).logMemLen exec.mem = t.logMemorySize
        -- `RunA.rows` [plain]: (withKeccakModels C₀ committed len freshW freshR).rowCounts exec.trace = rows
        -- `RunA.cols` [plain]: ((withKeccakModels C₀ committed len freshW freshR).columns (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints
        --   (input.word0, input.word1) exec)).toArray = cols
        -- `RunA.stack` [plain]: StackCut (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints (input.word0, input.word1) exec).q stack stackLog
        -- `RunA.bytecode` [plain]: stacked program = toArray
        -- `RunA.ladder` [plain]: ∃ config, ladder stackLog ρ = some config
        -- `RunA.aligned` [plain]: LayoutAligned layout
        -- `RunA.leaves` [plain]: LeavesSpec leaves✝ layout cols
        -- `RunA.busFollows` [plain]: BusFollowsSpec W
        -- `RunA.deg` [plain]: BusFormsDeg2 W
        -- `RunA.tableFollows` [plain]: TableFollowsSpec W
        -- `RunA.project` [plain]: ∀ (point : List E) (descs : List ClaimDesc) (B : InitialBasis), BasisOf (witnessOfRun (withKeccakModels C₀ committed len freshW freshR)
        --   program hints (input.word0, input.word1) exec).q stackLog layout point descs B → Project …
      .notChecked "RunA.logBytecode" "a statement on the model",
      .notChecked "RunA.logMem" "a statement on the model",
      .notChecked "RunA.rows" "a statement on the model",
      .notChecked "RunA.cols" "a statement on the model",
      .notChecked "RunA.stack" "a statement on the model",
      .notChecked "RunA.bytecode" "a statement on the model",
      .notChecked "RunA.ladder" "a statement on the model",
      .notChecked "RunA.aligned" "a statement on the model",
      .notChecked "RunA.leaves" "a statement on the model",
      .notChecked "RunA.busFollows" "a statement on the model",
      .notChecked "RunA.deg" "a statement on the model",
      .notChecked "RunA.tableFollows" "a statement on the model",
      .notChecked "RunA.project" "a statement on the model",
      -- `KeccakBuildA` [plain]: KeccakBuildA (withKeccakModels C₀ committed len freshW freshR) (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program
      --   hints (input.word0, input.word1) exec) (executeWith program hints (input.word0, input.word1)).2 W steps
        -- `KeccakBuildA.steps_eq` [plain]: steps = getD opKeccak 0
        -- `KeccakBuildA.reduction` [plain]: (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints (input.word0, input.word1) exec).keccakReduction
        --   = { shape := shape steps, steps := steps }
        -- `KeccakBuildA.column` [plain]: ∀ i < 50 * 2 ^ (shape steps).nLog, (qKeccakOf (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints
        --   (input.word0, input.word1) exec)).getD i 0 = (place (withKeccakModels C₀ committed len freshW freshR) (executeWith program hints (input.word0,  …
        -- `KeccakBuildA.qKeccak` [plain]: qKeccakOf (witnessOfRun (withKeccakModels C₀ committed len freshW freshR) program hints (input.word0, input.word1) exec) = getD
        --   qkeccak #[]
      .notChecked "KeccakBuildA.steps_eq" "a statement on the model",
      .notChecked "KeccakBuildA.reduction" "a statement on the model",
      .notChecked "KeccakBuildA.column" "a statement on the model",
      .notChecked "KeccakBuildA.qKeccak" "a statement on the model",
      -- `ReplayKeccaks` [plain]: ReplayKeccaks prog input adv t
      .notChecked "ReplayKeccaks" "a statement on the model"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
