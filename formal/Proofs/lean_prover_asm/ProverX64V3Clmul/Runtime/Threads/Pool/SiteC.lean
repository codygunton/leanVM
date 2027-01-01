import ProverX64V3Clmul.Runtime.Threads.Pool.WFoot

/-!
# `site_dispatch`'s `hC`, assembled (threads, step 2)

`site_dispatch` asks a footprint of every thread that is neither in the dispatch's `drain` (`InD`) nor in its phase
`Q` (thread 0 at its site's code, `site0_q`) at each move of the window. A worker stands at a place of its loop
(`WPos`, from the pool's invariant): at a walked place (`wpos_foot`), back from this dispatch's `drain` at its exit
(`ret_foot`), in a `drain` (then this dispatch's, so in `InD`), past a stop entry (none in the window) or on a path not
walked (PoolOff's footprint).

- `worker_hC`: a worker out of `InD` at a move of the window is within `Wo`/`Ro`, or `WrE` after its `drain`;
- `workers_hC`: `site_hC`'s `hW` for every worker below `T`, from where it stands (`wpos_upto`, the pool's invariant
  up to the window's end), no thread past `T` taking a step or holding a buffer;
- `site_hC`: `hC` for every thread: thread 0 out of `Q` and `InD` by `h0C`, each worker by `worker_hC`.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk ProverAsm.Threads.Site
open ProverAsm.Threads.Lift (At IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)

variable {X : Nat → MachineData} {job : Job} {J R : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
  {cell : Nat → BitVec 64} {S : Nat} {ctr : BitVec 64} {wk : Nat → Nat}

include hsys hsp in
/-- **A worker out of the dispatch's `drain` is within its footprint at a move `m` of the window**: from where it
stands (`WPos`). At a walked place its loop frame, `Bo`, the entry word and the pool's two words lie in `Wo`/`Ro`
(`hWw`, `hRw`); a worker in a `drain` is in this dispatch's (`hdr`, so not out of `InD`); at its exit it came back from
this dispatch's `drain` at `e` and took no step since (`hret`), `exited` in `Wo`/`Ro` and mapped (`ret_foot`); no
worker is past a stop entry (`hst`); on a path not walked its footprint is PoolOff's (`hoff`). -/
theorem worker_hC (hl : DispLay X job J R W cell S ctr) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205))) {p sp cura q56 cv : BitVec 64} (hnw : NoWrap p poolBytes) {T i N : Nat}
    (Wh : WorkerHyp k r p sp cura q56 cv T i N) {Bo : BitVec 64 → Prop}
    {D : Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    {a b m : Nat} (hpos : WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i m) (hmb : m < b)
    (hnin : ¬ InD r D n X AtStop b i m)
    (hF : ∀ j' m', a ≤ m' → m' < m →
      FootAt r j' m' (WrS r (InD r D n X AtStop b) (KpD D n b) n X W S wk B Wo j' m')
        (RdS r (InD r D n X AtStop b) n X job R W S wk Ro j' m'))
    (hWw : ∀ q, InRange (wframe sp) 80 q ∨ Bo q ∨ InRange (entryAt p) 8 q → Wo i m q)
    (hRw : ∀ q, InRange (wframe sp) 80 q ∨ InRange (p + BitVec.ofNat 64 0) 8 q ∨
      InRange (p + BitVec.ofNat 64 256) 8 q → Ro i m q)
    (hdr : (∃ n t₀, n ≤ m ∧ (r.s n).thr i = some t₀ ∧
      AtDrain k sp p (view t₀.st ((r.s n).view (arch lib Call Spawn) i)) ∧
      ∀ n', n ≤ n' → n' ≤ m → ¬ Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n') →
      InD r D n X AtStop b i m)
    (hret : (∃ t, (r.s m).thr i = some t ∧ t.mode = .run ∧ WReg k sp p 205 t.st) →
      D i ∧ a ≤ n i ∧ (∀ q, B i q → ¬ InRange ctr 8 q) ∧ ∃ e, n i < e ∧ e ≤ m ∧
        (∀ n', n i ≤ n' → n' < e → ¬ Ended r i (X i) AtStop n') ∧ ∀ m', e ≤ m' → m' < m → ¬ IS r i m')
    (hmX : Mapped ((r.s m).view (arch lib Call Spawn) i) (exitedAt p) 8)
    (hXW : ∀ q, InRange (exitedAt p) 8 q → Wo i m q) (hXR : ∀ q, InRange (exitedAt p) 8 q → Ro i m q)
    (hst : ¬ ∃ n₀, n₀ ≤ m ∧ StopAt r i n₀)
    (hoff : (∃ n₀, n₀ ≤ m ∧ OffFrom k r p sp cura q56 cv Bo i n₀ ∧ ∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
      FootAt r i m (Wo i m) (Ro i m)) :
    FootAt r i m (fun q ↦ Wo i m q ∨ (KpD D n b i m ∧ WrE r i (n i) (X i) W S (wk i) (B i) m q)) (Ro i m) := by
  rcases wpos_foot hsys hsp hp hlib hl201 hnw (Wh.mapG m) (Wh.mapE m) hpos with h | h | h | h | h
  · exact h.mono (fun q h ↦ .inl (hWw q h)) hRw
  · exact absurd (hdr h) hnin
  · obtain ⟨t, ht, hr, hw⟩ := h
    obtain ⟨hDi, ha, hBc, e, hne, hem, hnE, hstill⟩ := hret ⟨t, ht, hr, hw⟩
    have hin : InD r D n X AtStop b i (e - 1) := ⟨hDi, by omega, by omega, fun n' g1 g2 ↦ hnE n' g1 (by omega)⟩
    have hfd := (hF i (e - 1) (by omega) (by omega)).mono (Wr' := WrD r i (n i) (X i) W S (wk i) (B i) (e - 1))
      (fun q h ↦ h.elim (fun h ↦ h.2) fun h ↦ absurd hin h.1) fun _ h ↦ h
    exact (ret_foot hsys hsp hl hp hl205 hnw hDi hBc hne hem hmb hfd hstill ht hr hw hmX hXW).mono
      (fun _ h ↦ h) hXR
  · exact absurd h hst
  · exact (hoff h).mono (fun _ h ↦ .inl h) fun _ h ↦ h

include hsys hsp in
/-- **Every worker out of the dispatch's `drain` is within its footprint at each move of the window** (`site_hC`'s
`hW`): a worker `j < T` stands somewhere by `wpos_upto` (its premises `hWh`, what its paths not walked leave buffered
`hob`, its buffer at moment 0 `hb0`, the pool's invariant up to `b`), and then `worker_hC` with that worker's window
premises; a thread from `T` on takes no step and holds no buffer (`hnone`). -/
theorem workers_hC (hl : DispLay X job J R W cell S ctr) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205))) {p : BitVec 64} (hnw : NoWrap p poolBytes)
    (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8) (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8) {T N : Nat}
    {sp cura q56 cv : Nat → BitVec 64} {Bo : Nat → BitVec 64 → Prop}
    (hWh : ∀ j, 1 ≤ j → j < T → WorkerHyp k r p (sp j) (cura j) (q56 j) (cv j) T j N)
    (hob : ∀ j, 1 ≤ j → j < T → OffBuf k r p (sp j) (cura j) (q56 j) (cv j) j (Bo j) T N)
    (hb0 : ∀ j, 1 ≤ j → j < T → BufIn r j 0 (fun q ↦ InRange (wframe (sp j)) 80 q ∨ Bo j q))
    (hx0 : ∀ j, 1 ≤ j → j < T →
      Walked0 (lib := lib) (Call := Call) (Spawn := Spawn) k r p (sp j) (cura j) (q56 j) j → XAt r j (cura j) (cv j) 0)
    {D : Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    {a b : Nat} (hbN : b ≤ N) (hpool : ∀ m' ≤ b, PoolAt r p T m')
    (hnone : ∀ j m, T ≤ j → a ≤ m → m < b → ¬ IS r j m ∧ (r.s m).buf j = [])
    (hWw : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b →
      ∀ q, InRange (wframe (sp j)) 80 q ∨ Bo j q ∨ InRange (entryAt p) 8 q → Wo j m q)
    (hRw : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b → ∀ q, InRange (wframe (sp j)) 80 q ∨
      InRange (p + BitVec.ofNat 64 0) 8 q ∨ InRange (p + BitVec.ofNat 64 256) 8 q → Ro j m q)
    (hdr : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b → (∃ n t₀, n ≤ m ∧ (r.s n).thr j = some t₀ ∧
      AtDrain k (sp j) p (view t₀.st ((r.s n).view (arch lib Call Spawn) j)) ∧
      ∀ n', n ≤ n' → n' ≤ m → ¬ Ended r j (view t₀.st ((r.s n).view (arch lib Call Spawn) j)).data AtStop n') →
      InD r D n X AtStop b j m)
    (hret : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b →
      (∃ t, (r.s m).thr j = some t ∧ t.mode = .run ∧ WReg k (sp j) p 205 t.st) →
      D j ∧ a ≤ n j ∧ (∀ q, B j q → ¬ InRange ctr 8 q) ∧ ∃ e, n j < e ∧ e ≤ m ∧
        (∀ n', n j ≤ n' → n' < e → ¬ Ended r j (X j) AtStop n') ∧ ∀ m', e ≤ m' → m' < m → ¬ IS r j m')
    (hmX : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b → Mapped ((r.s m).view (arch lib Call Spawn) j) (exitedAt p) 8)
    (hXW : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b → ∀ q, InRange (exitedAt p) 8 q → Wo j m q)
    (hXR : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b → ∀ q, InRange (exitedAt p) 8 q → Ro j m q)
    (hst : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b → ¬ ∃ n₀, n₀ ≤ m ∧ StopAt r j n₀)
    (hoff : ∀ j m, 1 ≤ j → j < T → a ≤ m → m < b →
      (∃ n₀, n₀ ≤ m ∧ OffFrom k r p (sp j) (cura j) (q56 j) (cv j) (Bo j) j n₀ ∧
        ∀ m', n₀ < m' → m' ≤ m → ¬ Back k r j m') →
      FootAt r j m (Wo j m) (Ro j m)) :
    ∀ j m, 1 ≤ j → a ≤ m → m < b → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D n X AtStop b) (KpD D n b) n X W S wk B Wo j' m')
          (RdS r (InD r D n X AtStop b) n X job R W S wk Ro j' m')) → ¬ InD r D n X AtStop b j m →
      FootAt r j m (fun q ↦ Wo j m q ∨ (KpD D n b j m ∧ WrE r j (n j) (X j) W S (wk j) (B j) m q)) (Ro j m) := by
  intro j m hj ha hb hF hn
  by_cases hjT : j < T
  · exact worker_hC hsys hsp hl hp hlib hl201 hl205 hnw (hWh j hj hjT)
      (wpos_upto hsys hsp hp hlib hnw (hWh j hj hjT) (hob j hj hjT) (hb0 j hj hjT) (hx0 j hj hjT) hl201 hl205 hmapE
        hmapX hj hjT
        (M := m) (fun m' h ↦ hpool m' (by omega))
        (fun m' hm' j' h1 h2 h ↦ hst j' m h1 h2 ha hb ⟨m', by omega, h⟩) (by omega) m (Nat.le_refl _))
      hb hn hF (hWw j m hj hjT ha hb) (hRw j m hj hjT ha hb) (hdr j m hj hjT ha hb)
      (hret j m hj hjT ha hb) (hmX j m hj hjT ha hb) (hXW j m hj hjT ha hb) (hXR j m hj hjT ha hb)
      (hst j m hj hjT ha hb) (hoff j m hj hjT ha hb)
  · obtain ⟨hnis, hbe⟩ := hnone j m (by omega) ha hb
    exact ⟨fun h ↦ absurd h hnis, fun h ↦ absurd h hnis, fun e he ↦ by simp [hbe] at he⟩

/-- **`site_dispatch`'s `hC`**: thread 0 out of `Q` and `InD` is within its footprint (`h0C`: in the window that is
before the opening's store to the entry word), and each worker `j ≥ 1` is by `worker_hC`, from where it stands
(`hW`: `WPos`, the pool's invariant, with that worker's premises). -/
theorem site_hC {D : Nat → Prop} {n : Nat → Nat} {B : Nat → BitVec 64 → Prop} {Wo Ro : Nat → Nat → BitVec 64 → Prop}
    {Q : Nat → Nat → Prop} {a b : Nat}
    (h0C : ∀ m, a ≤ m → m < b → ¬ InD r D n X AtStop b 0 m → ¬ Q 0 m →
      FootAt r 0 m (fun q ↦ Wo 0 m q ∨ (KpD D n b 0 m ∧ WrE r 0 (n 0) (X 0) W S (wk 0) (B 0) m q)) (Ro 0 m))
    (hW : ∀ j m, 1 ≤ j → a ≤ m → m < b → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D n X AtStop b) (KpD D n b) n X W S wk B Wo j' m')
          (RdS r (InD r D n X AtStop b) n X job R W S wk Ro j' m')) → ¬ InD r D n X AtStop b j m →
      FootAt r j m (fun q ↦ Wo j m q ∨ (KpD D n b j m ∧ WrE r j (n j) (X j) W S (wk j) (B j) m q)) (Ro j m)) :
    ∀ j m, a ≤ m → m < b → (∀ j' m', a ≤ m' → m' < m →
        FootAt r j' m' (WrS r (InD r D n X AtStop b) (KpD D n b) n X W S wk B Wo j' m')
          (RdS r (InD r D n X AtStop b) n X job R W S wk Ro j' m')) → ¬ InD r D n X AtStop b j m → ¬ Q j m →
      FootAt r j m (fun q ↦ Wo j m q ∨ (KpD D n b j m ∧ WrE r j (n j) (X j) W S (wk j) (B j) m q)) (Ro j m) := by
  intro j m ha hb hF hn hq
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact h0C m ha hb hn hq
  · exact hW j m hj ha hb hF hn

end

end ProverAsm.Threads.Pool
