import ProverX64V3Clmul.Runtime.Threads.AltMove
import ProverX64V3Clmul.Ntt.Transform.MdDeep

/-!
# MdWalks' stretch at two moved hosts (BETWEEN-ALTLIB, round 6)

The conversion of `AltMove` applied once, to the whole landed stretch theorem, not per walk:

- `md_stretch`: transform from replicate's return (841) to the deep pass's call at 1021 (or to 1160), the landed
  `Call.s841` then `Call.s842_1021` (plain `step1`, no footprint);
- `md_stretch_run`: its two placements, each at a host with `x`'s label moved to its own fake `fᵢ`
  (`moveHost`), followed at the real host by the real run (`moved_run`) to the landed end, or to the first entry
  of the library, or to the first pc where `Moved` holds (the directives naming `x`).
-/

namespace ProverAsm.Threads.AltLib

open NativeRustcX64 NativeRustcX64.Sym NativeRustc ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.Transform ProverAsm.Statement.Commit

/-- **MdWalks' stretch's premises at a host**: those of the landed `Call.s841A` and `Call.s842_1021A`, but the
placement. -/
structure MdStart [Host] (c : Transform.Call) (k : Nat) (it : BitVec 64) (s : MachineState) : Prop where
  pre : Pre c
  itOk : c.ItOk it
  arg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q
  sh : c.OffShared it
  inl : c.InlShared it
  pub : c.PubShared it
  caller : c.CallerOff it
  pool : c.CallerPool it
  atS : c.AtM k it c841 (fun _ => True) s

/-- **MdWalks' stretch, whole, the landed theorems**: from replicate's return (841) to the deep pass's call (1021) or to
1160, `Call.s841` then `Call.s842_1021`. -/
theorem md_stretch [H : Host] {c : Transform.Call} {k : Nat} {it : BitVec 64} {s : MachineState}
    (hk : Placed AdditiveNttF64Transform.code k) (h : MdStart c k it s) :
    Eventually (step1 Host.exe) (c.MidEnd k it) s :=
  (Call.s841 h.pre hk h.itOk h.inl h.pub h.caller h.pool h.atS).bind fun _ h1 ↦
    Call.s842_1021 h.pre hk h.itOk h.arg h.sh h.inl h.pub h.caller h.pool h1

variable [K : Host] {lib : Int64 → Prop} {G : Type} {Calls : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Calls Spawn)} {tb : BitVec 64} {L : PoolLayout} {E Z : BitVec 64 → Prop}
  {H : List (BitVec 64 × Nat)} {F₁ F₂ : BitVec 64 → Prop}

/-- **MdWalks' stretch at the moments of the run, from two moved hosts** (`moved_run`): placement `i` is the landed
stretch at the host with `x`'s label at its fake `fᵢ` and transform at `k + 2`. -/
theorem md_stretch_run (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hT : TextOk lib)
    (hlow : ∀ k q, F₁ q ∨ F₂ q → ((r.s k).view (arch lib Calls Spawn) 0).get? q = none)
    (hM₁ : ∀ q, F₁ q → ¬ MineZ L E Z H q) (hM₂ : ∀ q, F₂ q → ¬ MineZ L E Z H q) (hF : ∀ q, F₁ q → ¬ F₂ q)
    (hFI : ∀ q, F₁ q → ¬ IdleW L q) (hEI : ∀ q, E q → ¬ IdleW L q)
    (x : Label) {f₁ f₂ : Int64} {n₁ n₂ : Nat} (hs₁ : f₁ + Int64.ofNat n₁ = K.layout.start)
    (hs₂ : f₂ + Int64.ofNat n₂ = K.layout.start) (hf₁ : ∀ k, (@Host.exe K).addrOf k ≠ f₁)
    (hf₂ : ∀ k, (@Host.exe K).addrOf k ≠ f₂) (hE₁ : ¬ K.library.entry f₁) (hE₂ : ¬ K.library.entry f₂)
    {k : Nat} (hk : Placed AdditiveNttF64Transform.code k)
    (hx : x ∉ Kraken.Program.labels AdditiveNttF64Transform.code)
    {c₁ c₂ : Transform.Call} {it₁ it₂ : BitVec 64} {s : MachineState} {m₂ : MachineData}
    (h₁ : @MdStart (moveHost K x f₁ n₁ hs₁ hf₁ hE₁) c₁ (k + 2) it₁ s)
    (h₂ : @MdStart (moveHost K x f₂ n₂ hs₂ hf₂ hE₂) c₂ (k + 2) it₂ ⟨m₂, s.pc⟩)
    (hb₁ : s.data.fsBase = Host.tp) (hb₂ : m₂.fsBase = Host.tp)
    (hs : Shape F₁ (MineZ L E Z H) s.data) (h2 : Second F₂ (MineZ L E Z H) s.data m₂) :
    RunsRun lib Calls Spawn r tb L E Z
      (EndTwo F₂ (MineZ L E Z H) H
        (fun t ↦ ((@Call.MidEnd (moveHost K x f₁ n₁ hs₁ hf₁ hE₁) c₁ (k + 2) it₁ t ∧ t.data.fsBase = Host.tp) ∨
          Host.library.entry t.pc) ∨ Moved K x f₁ t.pc)
        (fun t ↦ ((@Call.MidEnd (moveHost K x f₂ n₂ hs₂ hf₂ hE₂) c₂ (k + 2) it₂ t ∧ t.data.fsBase = Host.tp) ∨
          Host.library.entry t.pc) ∨ Moved K x f₂ t.pc)) s H :=
  moved_run hsys hsp hT hlow hM₁ hM₂ hF hFI hEI (md_stretch (H := moveHost K x f₁ n₁ hs₁ hf₁ hE₁) (placed_move hk hx) h₁)
    (md_stretch (H := moveHost K x f₂ n₂ hs₂ hf₂ hE₂) (placed_move hk hx) h₂) hb₁ hb₂ hs h2

end ProverAsm.Threads.AltLib
