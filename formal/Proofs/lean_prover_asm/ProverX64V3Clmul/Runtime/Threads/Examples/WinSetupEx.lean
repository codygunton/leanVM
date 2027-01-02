import ProverX64V3Clmul.Runtime.Threads.Examples.WinLayout

/-!
# `WinSetup` over the parked run (threads, the examples)

The run of `parked_run` at the example's layout (`Examples/WinLayout.lean`): thread 0 any thread, the worker parked
for ever, the memory `wMem` over `dEx` (the pool's 640 bytes, the entry word closed, the workers' array, the worker's
`Thread` with its count `3`, `CURRENT` holding the `Thread` plus 16, the worker's `errno` word). `winSetup_ex`:
`WinSetup` at every horizon, from the library's and the host's premises (`ExHyp`).
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool

section
variable [Host]

/-- Byte `j` of the pool: the entry word closed (`2 ^ 63`), the workers' array and its length, zero elsewhere. -/
def poolB (j : Nat) : UInt8 :=
  if 256 ≤ j ∧ j < 264 then byteOf (2 ^ 63) (j - 256)
  else if 576 ≤ j ∧ j < 584 then byteOf wL.wp.toNat (j - 576)
  else if 584 ≤ j ∧ j < 592 then byteOf 2 (j - 584)
  else 0

/-- Byte `j` of the worker's `Thread`: its strong count `3` (the array's handle, `CURRENT`, the parking's clone), its
weak count `1`, its parker `PARKED`. -/
def recB (j : Nat) : UInt8 :=
  if j < 8 then byteOf 3 j else if 8 ≤ j ∧ j < 16 then byteOf 1 (j - 8)
  else if 40 ≤ j ∧ j < 44 then byteOf 4294967295 (j - 40) else 0

/-- **The example's memory under the worker's frame and parker**. -/
def dEx : DataMem :=
  fillW wL.p poolB 640 <| fillW wL.wp (fun _ ↦ 0) 48 <| fillW (wL.record 1) recB 48 <|
    fillW (wcura 1) (byteOf (wL.record 1 + 16#64).toNat) 8 <| fillW ((wL.tls 1).1 + wL.errnoOff) (fun _ ↦ 0) 4 ∅

/-- `wMem` off the frame and the parker is the memory under it. -/
theorem wMem_off {G : Type} (c : Cyc G) (d : DataMem) {q : BitVec 64} (h1 : ¬ InRange (wframe c.f.sp) 80 q)
    (h2 : ¬ InRange c.pk 4 q) : (wMem c d).get? q = d.get? q := by
  have h1' : ¬ (q - wframe c.f.sp).toNat < 80 := h1
  have h2' : ¬ (q - c.pk).toNat < 4 := h2
  unfold wMem
  rw [fillW_get _ _ _ 80 (by decide)]
  simp only [h1', ite_false]
  rw [fillW_get _ _ _ 4 (by decide)]
  simp only [h2', ite_false]

omit [Host] in
theorem add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The example's premises on the library and the host**: the library's text and places, its futex and
`MapsKept`, its state `g0` in order and owning nothing, the loop placed, a runtime with no stack budget, and the
host's two label facts (`current_dtpoff_recorded`, `topo_nowrap_recorded`). -/
structure ExHyp (lib : Int64 → Prop) (Call : LibCalls G)
    (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop) (k : Nat)
    (rt : Runtime) (g0 : G) : Prop where
  hT : TextOk lib
  hp : Placed Closure0Closure1Closure12.code k
  hsys : lib (Kraken.label! "syscall")
  hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc
  hns : ∀ tb g st g' st' o, Spawn tb g st g' st' o → st.pc ≠ Kraken.label! "syscall"
  FC : FutexCalls rt Call wL.errnoOff
  hMK : MapsKept Call
  ok : Call.ok g0
  own : ∀ q, ¬ Call.own g0 q
  hb0 : rt.budget = 0
  hco : CurIn (addrOf currentDtpoffLabel)
  htn : NoWrap (addrOf topologyLabel) topoBytes

variable {k : Nat} {rt : Runtime} {g0 : G}

theorem ExHyp.cyc (E : ExHyp lib Call Spawn k rt g0) :
    CycHyp lib Call Spawn (wCyc k rt g0) (wMem (wCyc k rt g0) dEx) :=
  cycHyp_of _ _ (wLay0 k rt g0) E.hT E.hp E.hsys E.hsp E.FC E.ok E.own
    (show (wsp0 1 - 376#64).toNat % 16 = 0 by decide) E.hb0

/-- **The example's run**: thread 0 `t0` never moves, the worker is parked for ever. -/
theorem ex_run (E : ExHyp lib Call Spawn k rt g0) (t0 : Thr MachineState) :
    ∃ r : Run (arch lib Call Spawn), r.s 0 = parkS (wCyc k rt g0) t0 dEx ∧ (∀ n, r.who n = 1) ∧
      ∀ n, CycInv lib Call Spawn (wCyc k rt g0) (wMem (wCyc k rt g0) dEx) (parkS (wCyc k rt g0) t0 dEx) (r.s n) :=
  parked_run _ (show (1 : Nat) ≠ 0 by decide) t0 dEx (wLay0 k rt g0) E.cyc

/-- A pool byte is off the worker's frame and parker. -/
theorem pool_off {i : Nat} (hi : i < 640) :
    ¬ (wCyc k rt g0).Wb (wL.p + BitVec.ofNat 64 i) := by
  simp only [Cyc.Wb, Cyc.Fr, Cyc.pk, wCyc, wpf, wsp0, wL, ite_true, InRange, wframe]
  rintro (h | h) <;> bv_omega

/-- A pool byte of the example's memory. -/
theorem pool_M0 {i : Nat} (hi : i < 640) :
    ((wMem (wCyc k rt g0) dEx).get? (wL.p + BitVec.ofNat 64 i)).isSome := by
  have h := pool_off (k := k) (rt := rt) (g0 := g0) hi
  rw [wMem_off _ _ (fun h' ↦ h (.inl h')) (fun h' ↦ h (.inr h')), dEx, fillW_at _ (by decide) hi]
  rfl

variable {t0 : Thr MachineState} {S : Sys MachineState DataMem Ent G}

/-- **The pool's bytes are mapped on the worker's view**, at every state of the cycle. -/
theorem pool_view (I : CycInv lib Call Spawn (wCyc k rt g0) (wMem (wCyc k rt g0) dEx) (parkS (wCyc k rt g0) t0 dEx) S)
    {i : Nat} (hi : i < 640) : ((S.view (arch lib Call Spawn) 1).get? (wL.p + BitVec.ofNat 64 i)).isSome := by
  have h := pool_off (k := k) (rt := rt) (g0 := g0) hi
  have := I.view _ (fun h' ↦ h (.inl h'))
  rw [show S.view (arch lib Call Spawn) 1 = S.view (arch lib Call Spawn) (wCyc k rt g0).i from rfl, this]
  exact pool_M0 hi

/-- **The pool's bytes are mapped in memory**, at every state of the cycle. -/
theorem pool_mem (I : CycInv lib Call Spawn (wCyc k rt g0) (wMem (wCyc k rt g0) dEx) (parkS (wCyc k rt g0) t0 dEx) S)
    {i : Nat} (hi : i < 640) : (S.mem.get? (wL.p + BitVec.ofNat 64 i)).isSome := by
  rw [cyc_mem I _ (pool_off hi)]
  exact pool_M0 hi

/-- **The worker is at no place of the way back**, at every state of the cycle. -/
theorem cpos_back (hsys : lib (Kraken.label! "syscall")) (hT : TextOk lib) (hp : Placed Closure0Closure1Closure12.code k)
    {c : Cyc G} (hk : c.k = k) (h : CPos lib Call Spawn c S) :
    ∃ t, S.thr c.i = some t ∧ ¬ BackPc k t.st.pc := by
  subst hk
  have sys : ¬ BackPc c.k (Kraken.label! "syscall") := by
    have e55 := addr_of_label hp (j := 55) (by decide +kernel)
    have e66 := addr_of_label hp (j := 66) (by decide +kernel)
    have off : ∀ j, j < Closure0Closure1Closure12.code.length → 0 < Host.layout.size (c.k + j) →
        Host.addrOf (c.k + j) ≠ Kraken.label! "syscall" := fun j hj hz e ↦ loopOff hT hp hj hz (e ▸ hsys)
    rintro (h | h | h)
    · exact off 56 (by decide +kernel) (size_of_instr hp (by decide +kernel)) (e55.trans h.symm)
    · exact off 67 (by decide +kernel) (size_of_instr hp (by decide +kernel)) (e66.trans h.symm)
    · exact off 195 (by decide +kernel) (size_of_instr hp (by decide +kernel)) h.symm
  rcases h with ⟨t, ht, -, -, -, hf⟩ | ⟨t, ht, -, -, -, hf⟩ | ⟨t, s, ht, -, -, hat, he⟩
  · exact ⟨t, ht, (show t.st.pc = _ from hf.1.1.1) ▸ sys⟩
  · exact ⟨t, ht, (show t.st.pc = _ from hf.1.1.1) ▸ sys⟩
  · have hpc : t.st.pc = s.pc := congrArg (·.pc) hat.1
    refine ⟨t, ht, ?_⟩
    rw [hpc]
    cases he with
    | done _ hg =>
      rcases hg with hg | hg | hg
      · rw [hg.1.pc]; exact not_back_of_size hp (pos154 hp) (by decide)
      · rw [hg.1.pc]; exact not_back_of_size hp (pos160 hp) (by decide)
      · rw [show s.pc = _ from hg.1.1.1]; exact sys
    | step _ _ hs _ =>
      obtain ⟨j, h1, h2, h3⟩ := hs.1.2
      rw [h1]
      exact not_back_of_size hp h2 ⟨fun e ↦ h3 (by subst e; decide), fun e ↦ h3 (by subst e; decide),
        fun e ↦ h3 (by subst e; decide)⟩

/-- **`WinSetup` over the example's run**, at any horizon. -/
theorem winSetup_ex (E : ExHyp lib Call Spawn k rt g0) {r : Run (arch lib Call Spawn)}
    (h0 : r.s 0 = parkS (wCyc k rt g0) t0 dEx) (hw : ∀ n, r.who n = 1)
    (hI : ∀ n, CycInv lib Call Spawn (wCyc k rt g0) (wMem (wCyc k rt g0) dEx) (parkS (wCyc k rt g0) t0 dEx) (r.s n))
    (Hz : Nat → Prop) :
    WinSetup lib Call Spawn r wL rt k wsp0 wnum (wBo rt) (fun _ _ ↦ False) (fun _ _ _ ↦ False) wbox (BlEx wL)
      HostImage (ThEx wL) Hz := by
  have hfr0 : MapInv (wCyc k rt g0).Fr (r.s 0) := by
    rw [h0]
    refine ⟨fun q hq ↦ ?_, fun j e he ↦ by simp [parkS] at he⟩
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 80 ∧ q = wframe (wCyc k rt g0).f.sp + BitVec.ofNat 64 i :=
      ⟨(q - wframe (wCyc k rt g0).f.sp).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
    show ((wMem (wCyc k rt g0) dEx).get? _).isSome
    rw [frame_at _ _ hi]; rfl
  have hfr := cyc_mapped E.cyc E.hMK E.hns hw hI hfr0
  have hpoolV : ∀ m (a : BitVec 64) (o : Nat), o + 8 ≤ 640 → a = wL.p + BitVec.ofNat 64 o →
      Mapped ((r.s m).view (arch lib Call Spawn) 1) a 8 := fun m a o ho ha i hi ↦ by
    rw [ha, add_ofNat]; exact pool_view (hI m) (by omega)
  have hpoolM : ∀ m (a : BitVec 64) (o : Nat), o + 8 ≤ 640 → a = wL.p + BitVec.ofNat 64 o →
      Mapped (r.s m).mem a 8 := fun m a o ho ha i hi ↦ by
    rw [ha, add_ofNat]; exact pool_mem (hI m) (by omega)
  refine
    { htn := E.htn
      hnw := by unfold NoWrap; decide
      hT0 := by decide
      hT4 := by decide
      hT32 := by decide
      hnone := fun j m hj ↦ ⟨fun h ↦ by have := h.1; rw [hw] at this; rw [wT] at hj; omega,
        ((hI m).others j (by rw [wT] at hj; show j ≠ 1; omega)).2⟩
      hT := fun m _ ↦ by rw [hw, wT]; decide
      hok := fun m _ ↦ (hI m).glib ▸ E.ok
      hmapG := fun j m h1 h2 _ ↦ by obtain rfl := worker_one h1 h2; exact hpoolV m _ 0 (by decide) rfl
      hmapE := fun j m h1 h2 _ ↦ by obtain rfl := worker_one h1 h2; exact hpoolV m _ 256 (by decide) rfl
      hmapEm := fun m _ ↦ hpoolM m _ 256 (by decide) rfl
      hmapXm := fun m _ ↦ hpoolM m _ 384 (by decide) rfl
      hmX := fun j m h1 h2 _ ↦ by obtain rfl := worker_one h1 h2; exact hpoolV m _ 384 (by decide) rfl
      mapF := fun j m h1 h2 _ ↦ by
        obtain rfl := worker_one h1 h2
        exact fun i hi ↦ (hfr m).view 1 (LibcWitness.inRange_ofNat hi (by decide))
      refused := fun j h1 h2 ↦ by
        obtain rfl := worker_one h1 h2
        refine fun _ _ _ _ m _ _ ↦ ⟨fun _ ↦ ⟨fun q ⟨hq, _⟩ ↦ ?_, fun e he ↦ .inr fun y hy hF ↦ ?_⟩, ?_⟩
        · have hq' : ¬ (wCyc k rt g0).Fr q := by
            rcases hq with hq | hq
            · simp only [WordByte, entryAt, exitedAt, Cyc.Fr, wCyc, wpf, wsp0, wL, ite_true, InRange, wframe] at hq ⊢
              rcases hq with hq | hq <;> bv_omega
            · exact fun h ↦ hq (.inl h)
          show ((r.s (m + 1)).view (arch lib Call Spawn) (wCyc k rt g0).i).get? q =
            ((r.s m).view (arch lib Call Spawn) (wCyc k rt g0).i).get? q
          rw [(hI (m + 1)).view q hq', (hI m).view q hq']
        · have hW := (hI (m + 1)).buf e he y hy
          rcases hF with hF | hF
          · simp only [WordByte, entryAt, exitedAt, Cyc.Wb, Cyc.Fr, Cyc.pk, wCyc, wpf, wsp0, wL, ite_true, InRange,
              wframe] at hF hW
            rcases hF with hF | hF <;> rcases hW with hW | hW <;> bv_omega
          · rcases hW with hW | hW
            · exact hF (.inl hW)
            · exact hF (.inr (.inr (.inr (.inl hW))))
        · rintro ⟨t, ht, hb⟩
          obtain ⟨t', ht', hnb⟩ := cpos_back E.hsys E.hT E.hp rfl (hI m).pos
          rw [show (wCyc k rt g0).i = 1 from rfl, ht] at ht'
          cases ht'
          exact hnb hb
      hpk := fun j h1 h2 n₀ t₀ _ ht hpk ↦ by
        obtain rfl := worker_one h1 h2
        obtain ⟨t', ht', htb, hpc⟩ := cpos_pc E.hT E.hp (hI n₀).pos
        rw [show (wCyc k rt g0).i = 1 from rfl, ht] at ht'
        cases ht'
        rcases hpc with h | ⟨-, hm⟩
        · have e : Host.addrOf (k + 69) = Kraken.label! "syscall" := hpk.1.symm.trans h
          exact absurd (by rw [e]; exact E.hsys) (loopOff E.hT E.hp (by decide +kernel)
            (size_of_instr E.hp (by decide +kernel)))
        · exact ⟨hm, htb⟩
      hBo := fun _ _ _ _ h ↦ h
      xF := wxF E.hco
      bog := wbog rt E.hb0
      hPA := wPoolApart rt E.hb0 E.hco
      hKb := fun _ _ _ h ↦ h.elim
      poolLive := fun _ _ _ hq ↦ .inl ⟨wL.p, poolBytes, ⟨rfl, rfl⟩, hq⟩ }

end

end ProverAsm.Threads.Examples
