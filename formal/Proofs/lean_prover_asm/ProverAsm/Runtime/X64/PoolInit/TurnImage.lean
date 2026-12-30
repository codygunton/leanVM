module

public import ProverAsm.Runtime.X64.PoolInit.TurnTail
public import ProverAsm.Runtime.X64.PoolInit.TurnFormat

/-!
# The turn from its callees (x86-64)

The image's facts that a turn reads follow from the setup's precondition (`SpawnImage`). So what is left of `TurnHyps` is
the contracts of the functions the turn calls (`TurnCallees`), and `TurnOpen`: `CreateCall`, which `create_call` proves, and the gates of the five calls that may fail (`TurnGates`).
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.Pool.ParallelPoolClosure02
open ProverX64V3Clmul.DispKit (CallGate)

@[expose] public section

/-- **The functions a turn calls, and where its code is**: the closure's at `k`. Each
contract has its own producer; `ids` is open; `cxa` is a named option: the C library has `__cxa_thread_atexit_impl`. -/
structure TurnCallees [Host] (rt : Runtime) (Sc k : Nat) (A : Attrs) (E : MachineState → Prop) : Prop where
  placed : NativeRustcX64.Placed code k
  ids : IdExhaustedAt k E
  alloc : ∀ st, AllocStop st → E st
  stack : 16 ≤ Sc
  format : NameFormatSpec rt Sc
  getenv : Getenv0UnsetSpec rt Sc minStackKey
  new : ThreadNewSpec rt Sc
  reg : RegisterDtorSpec rt Sc
  drop : HooksDropSpec rt Sc
  malloc : MallocSpec rt Sc
  libc : SpawnLibc rt A Sc
  cxa : CxaThreadAtexitLinked

/-- **The gates of the five calls of a turn that may fail**, by the place of the stop. -/
structure TurnGates [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m : MachineData) (p wp : BitVec 64) (A : Attrs) (E : MachineState → Prop) : Prop where
  init : CallGate E "pthread_attr_init" (Host.addrOf (k + 443)) RaxErr (SiteAt k 646)
  size : CallGate E "pthread_attr_setstacksize" (Host.addrOf (k + 469)) (fun m ↦ RaxErr m ∧ (reg m .rax).setWidth 32 ≠ 22#32) (SiteAt k 657)
  again : CallGate E "pthread_attr_setstacksize" (Host.addrOf (k + 482)) RaxErr (TwiceAt k rt Sc σ c P tb off T m p wp A)
  destroy : CallGate E "pthread_attr_destroy" (Host.addrOf (k + 496)) RaxErr (SiteAt k 694)
  gate : CallGate E "pthread_create" (Host.addrOf (k + 491)) RaxErr (NoThreadAt k rt Sc σ c P tb off T m p wp A)

/-- **What this module leaves of a turn's own code.** -/
structure TurnOpen [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat)
    (m : MachineData) (p wp : BitVec 64) (A : Attrs) (E : MachineState → Prop) : Prop where
  create : CreateCall k rt Sc σ c P tb off T m p wp A E
  gates : TurnGates k rt Sc σ c P tb off T m p wp A E

end

public section

variable [Host] {rt : Runtime} {Sc k : Nat} {σ : RtState} {c P tb p wp : BitVec 64} {off T : Nat} {m : MachineData}
  {A : Attrs} {E : MachineState → Prop}

omit [Host] in
/-- **The name's text**, from the image. -/
theorem SpawnImage.text [Kraken.Labels] (hi : SpawnImage Sc σ c P tb m) : NameText Sc σ c P tb m where
  template := hi.consts (poolNameTemplateLabel, 12) (by simp [poolConsts])
  bytes := by
    have e : fmtTemplate namePieces = poolNameTemplate := by decide
    rw [e]
    exact hi.template
  regions := fun r hr ↦ by
    simp only [fmtConstRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hi.consts (".Lanon.0f363c1c2085502831f1e7e323c26323.194", 200) (by simp [poolConsts])
    · exact hi.consts (topoStrWriteTable, 32) (by simp [poolConsts])
  consts := ⟨by
    have e : fmtDigits = topoDigits := by decide +kernel
    rw [e]
    exact hi.digits, hi.writeStr⟩

/-- **A turn, from its callees**: the image's facts are the precondition's. -/
theorem turn_hyps (hc : TurnCallees rt Sc k A E) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m)
    (ho : TurnOpen k rt Sc σ c P tb off T m p wp A E) : FirstHalf k rt Sc σ c P tb off T m p wp E ∧
      AttrHyps k rt Sc σ c P tb off T m p wp A E ∧ TailHyps k rt Sc σ c P tb off T m p wp A E := by
  have hi := hs.image
  have hsl : ∀ l ∈ poolLibcSyms, SlotRead Sc σ c P tb m l := fun l hl ↦
    hi.slots l (List.mem_cons_of_mem _ (List.mem_append_left _ hl))
  refine ⟨⟨hc.placed, hc.alloc, hc.ids, hc.stack, name_call hc.alloc hc.format hi.text h hs, hc.getenv, hc.new, hc.reg,
      hc.drop, hc.malloc, hc.cxa, hi.consts (nulMask, 16) (by simp [poolConsts, nulMask]), hi.alError, hsl _ (by simp [poolLibcSyms]),
      hi.consts (".LCPI1071_0", 16) (by simp [poolConsts]), hi.alConst, hsl _ (by simp [poolLibcSyms])⟩,
    ⟨hc.placed, hc.libc, fun l hl ↦ hsl l ?_, hi.consts (minStackNameLabel, 23) (by simp [poolConsts]),
      hi.dlName, ho.gates.init, ho.gates.size, ho.gates.again, ho.gates.destroy⟩, ho.create, ho.gates.gate, fun l hl ↦ hsl l ?_⟩ <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [poolLibcSyms]

/-- **One turn of the spawn loop with what follows it**, from its callees and what is open of its own code. -/
theorem spawnTurn_of (hc : TurnCallees rt Sc k A E) (ho : ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m →
    SpawnReady Sc σ c P tb m → TurnOpen k rt Sc σ c P tb off T m p wp A E) : SpawnTurnThen rt Sc off k tb E :=
  spawn_turn (A := A) (E := E) fun σ c P T m p wp h hs ↦ by
    obtain ⟨h1, h2, h3⟩ := turn_hyps hc h hs (ho σ c P T m p wp h hs)
    exact ⟨h1, h2, h3⟩

end

#guard_axioms spawnTurn_of

end ProverAsm.Runtime.X64.PoolInit
