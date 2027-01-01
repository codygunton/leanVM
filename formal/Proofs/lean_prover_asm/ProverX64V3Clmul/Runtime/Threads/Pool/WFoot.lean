import ProverX64V3Clmul.Runtime.Threads.Pool.Site0Run

/-!
# A worker back from `drain`, within its footprint (threads, step 2)

Between `drain`'s end and its exit (205, `WPos.ret`) a worker's buffer still names what `drain` wrote. In a
dispatch that is `WrE` (`site_dispatch`'s `hC` allows it beside `Wo`): from the worker's footprint at its last move
in `drain` (`wrE_after`), kept while it takes no step (`bufIn_still`).

- `bufIn_still`: a buffer clause stays while the thread takes no step;
- `ret_foot`: a worker at its exit, back from `drain` at `e` and no step since, reads and writes only `exited`, its
  buffer naming only what `drain` left.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk ProverAsm.Threads.Site
open ProverAsm.Threads.Lift (At IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **A buffer clause stays while the thread takes no step**: from `e` to `m`. -/
theorem bufIn_still {j e : Nat} {B : BitVec 64 → Prop} (h : BufIn r j e B) :
    ∀ m, e ≤ m → (∀ m', e ≤ m' → m' < m → ¬ IS r j m') → BufIn r j m B := by
  intro m hem
  induction m, hem using Nat.le_induction with
  | base => exact fun _ ↦ h
  | succ m hem ih =>
    intro hs
    exact bufIn_next (ih fun m' h1 h2 ↦ hs m' h1 (by omega)) fun hIS ↦ absurd hIS (hs m hem (by omega))

variable {X : Nat → MachineData} {job : Job} {J R : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
  {cell : Nat → BitVec 64} {S : Nat} {ctr : BitVec 64} {wk : Nat → Nat}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)

include hsys hsp in
/-- **A worker at its exit, back from `drain`, is within its footprint** (`site_dispatch`'s `hC` at `WPos.ret`):
worker `i` of the dispatch entered `drain` at `n i` in the window and it first ended at `e` (`hnE`); from `e` to `m`
it takes no step and at `m` it stands at the exit (205). Given the footprints before `m` (`hC`'s), it reads and
writes only `exited` (within `Wo i m`), its buffer naming only what `drain` left (`WrE`). -/
theorem ret_foot (hl : DispLay X job J R W cell S ctr) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hl205 : ¬ lib (Host.addrOf (k + 205))) {p sp : BitVec 64} (hnw : NoWrap p poolBytes)
    {D : Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    {a b i e m : Nat} (hDi : D i) (hBc : ∀ q, B i q → ¬ InRange ctr 8 q) (ha : a ≤ n i) (hne : n i < e)
    (hem : e ≤ m) (hmb : m < b) (hnE : ∀ n', n i ≤ n' → n' < e → ¬ Ended r i (X i) n')
    (hF : ∀ j' m', a ≤ m' → m' < m →
      FootAt r j' m' (WrS r (InD r D n X b) (KpD D n b) n X W S wk B Wo j' m')
        (RdS r (InD r D n X b) n X job R W S wk Ro j' m'))
    (hstill : ∀ m', e ≤ m' → m' < m → ¬ IS r i m') {t : Thr MachineState} (ht : (r.s m).thr i = some t)
    (hr : t.mode = .run) (hw : WReg k sp p 205 t.st)
    (hmX : Mapped ((r.s m).view (arch lib Call Spawn) i) (exitedAt p) 8)
    (hXW : ∀ q, InRange (exitedAt p) 8 q → Wo i m q) :
    FootAt r i m (fun q ↦ Wo i m q ∨ (KpD D n b i m ∧ WrE r i (n i) (X i) W S (wk i) (B i) m q))
      (InRange (exitedAt p) 8) := by
  have hin : InD r D n X b i (e - 1) := ⟨hDi, by omega, by omega, fun n' g1 g2 ↦ hnE n' g1 (by omega)⟩
  have hfd : FootAt r i (e - 1) (WrD r i (n i) (X i) W S (wk i) (B i) (e - 1)) (fun _ ↦ True) :=
    (hF i (e - 1) (by omega) (by omega)).mono (fun q h ↦ h.elim (fun h ↦ h.2) fun h ↦ absurd hin h.1)
      fun _ _ ↦ trivial
  have hb := wrE_after hfd (fun q hq ↦ by rw [hl.ctrX i]; exact hBc q hq) (fun q hw hq ↦ wrAt_ctr hl hw hq)
    (by omega)
  rw [show e - 1 + 1 = e by omega] at hb
  exact foot_exit hsys hsp hp hl205 hnw ht hr hw hmX (bufIn_still hb m hem hstill)
    (fun q h ↦ .inr ⟨⟨hDi, by omega, hmb⟩, h.mono hem⟩) fun q h ↦ .inl (hXW q h)

end

end ProverAsm.Threads.Pool
