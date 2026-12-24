module

public import Elf.X64.Sym
public import Elf.X64.Sym.Bytes
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Runtime.Bytes
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# Runs that never return, for the contract checks (untrusted)

What the countermodels of the runtime's old contracts (`OncePreGap`, …) share. `meet`: two
inevitable sets meet on every run; `never`: `False` is never inevitable (every step has a
successor); `eventually_stuck`: at an address where no directive starts the machine stays, so what is
inevitable there holds already. With a walk to such an address and a return that would have to be
there too at another RSP, a contract's return is never reached.
-/

namespace ProverAsm.Runtime.Gap

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

public section

/-! ## Runs that cannot end -/

theorem all_and {post post' : MachineState → Prop} (e : Kraken.Effects MachineData) :
    e.All post → e.All post' → e.All (fun x ↦ post x ∧ post' x) := by
  induction e with
  | done a => exact fun h h' ↦ ⟨h, h'⟩
  | @undefined α _ ret ih => exact fun h h' v ↦ ih v (h v) (h' v)
  | require_read_access _ ok ih => exact fun h h' ↦ ih () h h'
  | require_write_access _ ok ih => exact fun h h' ↦ ih () h h'
  | require_exec_access _ ok ih => exact fun h h' ↦ ih () h h'
  | _ => intro h; exact (h : False).elim

theorem all_exists {post : MachineState → Prop} (e : Kraken.Effects MachineData) :
    e.All post → ∃ x, post x := by
  induction e with
  | done a => exact fun h ↦ ⟨a, h⟩
  | @undefined α _ ret ih => exact fun h ↦ ih (Kraken.NondetSupportingType.from_hash 0) (h _)
  | require_read_access _ ok ih => exact fun h ↦ ih () h
  | require_write_access _ ok ih => exact fun h ↦ ih () h
  | require_exec_access _ ok ih => exact fun h ↦ ih () h
  | _ => intro h; exact (h : False).elim

section
variable [Host]

/-- Two postconditions of one step hold together. -/
theorem step1_and {s : MachineState} {A B : MachineState → Prop} (h : step1 Host.exe s A)
    (h' : step1 Host.exe s B) : step1 Host.exe s (fun x ↦ A x ∧ B x) :=
  all_and _ h h'

/-- A step has a successor. -/
theorem step1_exists {s : MachineState} {A : MachineState → Prop} (h : step1 Host.exe s A) :
    ∃ x, A x :=
  all_exists _ h

/-- **Two inevitable sets meet**: on every run one of them is reached first, the other still
inevitable from there. -/
theorem meet {P Q : MachineState → Prop} {s : MachineState}
    (hP : Eventually (step1 Host.exe) P s) (hQ : Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe)
      (fun t ↦ (P t ∧ Eventually (step1 Host.exe) Q t) ∨ (Q t ∧ Eventually (step1 Host.exe) P t)) s := by
  induction hP with
  | done s hs => exact .done _ (.inl ⟨hs, hQ⟩)
  | step s mid hs hmid ih =>
    cases hQ with
    | done _ hq => exact .done _ (.inr ⟨hq, .step s mid hs hmid⟩)
    | step _ mid' hs' hmid' =>
      exact .step s _ (step1_and hs hs') fun x hx ↦ ih x hx.1 (hmid' x hx.2)

/-- Nothing is inevitable that never holds: every step has a successor. -/
theorem never {s : MachineState} (h : Eventually (step1 Host.exe) (fun _ ↦ False) s) : False := by
  induction h with
  | done _ h => exact h
  | step _ mid hs _ ih =>
    obtain ⟨x, hx⟩ := step1_exists hs
    exact ih x hx

/-- At an address where no directive starts, a step leaves the state as it is. -/
theorem step1_stuck {s : MachineState} {A : MachineState → Prop}
    (hna : Host.exe.directivesAtAddress s.pc = []) (h : step1 Host.exe s A) : A s := by
  unfold step1 Executable.step at h
  simp only [hna, Directives.interp] at h
  exact h

/-- At an address where no directive starts, what is inevitable holds already. -/
theorem eventually_stuck {X : MachineState → Prop} {s : MachineState}
    (hna : Host.exe.directivesAtAddress s.pc = []) (h : Eventually (step1 Host.exe) X s) : X s := by
  induction h with
  | done _ h => exact h
  | step s mid hs _ ih => exact ih s (step1_stuck hna hs) hna

end

/-- A store of 8 bytes leaves the bytes outside them. -/
theorem get?_storeInt_out {d : DataMem} {A p : BitVec 64} {v : Int} (h : ¬ InRange A 8 p) :
    (Mem.storeInt d A 8 v).get? p = d.get? p := by
  rw [get?_storeInt _ _ _ 8 _ (by decide)]
  split
  · exact absurd ‹_› h
  · rfl

/-- Two nonempty ranges, apart when no byte of the second is in the first. -/
theorem apart_of_no_byte {b g : BitVec 64} {n n' : Nat} (hn : 0 < n) (hb : b.toNat + n ≤ 2 ^ 64)
    (h : ∀ i < n', ¬ InRange b n (g + BitVec.ofNat 64 i)) (hn' : 0 < n' := by decide) : Apart b n g n' := by
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases hle : b.toNat ≤ g.toNat
  · refine h 0 (by omega) ?_
    rw [inRange_iff hb, BitVec.add_zero]; omega
  · have := b.isLt
    refine h (b.toNat - g.toNat) (by omega) ?_
    rw [inRange_iff hb, toNat_add_of_lt (by omega)]; omega

/-- A stack of `S` bytes holds one of `S' ≤ S`. -/
theorem stackOk_down {m : MachineData} {S S' : Nat} (h : StackOk m S) (hle : S' ≤ S) : StackOk m S' := by
  obtain ⟨hR, htop, hmap⟩ := h
  refine ⟨by omega, htop, fun i hi ↦ ?_⟩
  have e1 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hR
  have e2 : (rspOf m - BitVec.ofNat 64 S').toNat = (rspOf m).toNat - S' :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  have heq : rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - S' + i) =
      rspOf m - BitVec.ofNat 64 S' + BitVec.ofNat 64 i :=
    BitVec.eq_of_toNat_eq (by
      rw [toNat_add_of_lt (by rw [e1]; omega), toNat_add_of_lt (by rw [e2]; omega), e1, e2]; omega)
  rw [← heq]
  exact hmap _ (by omega)

theorem natOfBytes_range (f : Nat → UInt8) : ∀ n,
    Nat.ofBytes ((List.range n).map f) = ((List.range n).map fun i => (f i).toNat * 256 ^ i).sum
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      natOfBytes_append_single, natOfBytes_range f n, List.sum_append, List.length_map,
      List.length_range]
    simp [Nat.mul_comm]

/-- **A word the environment loads** is the `WordAt` at its address. -/
theorem load_wordAt [Kraken.Labels] {env : Env} {r o v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 v) :
    env.load r o 8 = BitVec.ofNat 64 v := by
  unfold Env.load
  rw [ofBytes_natCast, BitVec.ofInt_natCast, natOfBytes_range, ← h.2]
  unfold ProverAsm.Runtime.wordOf
  congr 2
  apply List.map_congr_left
  intro i _
  rw [addr_add]

/-- **The runtime's precondition after writes** to bytes `W` it does not own, none a GOT slot's, RSP
and the mapped bytes kept. -/
theorem rtPre_of_writes [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    {W : BitVec 64 → Prop} (h : RtPre rt S σ m) (hr : rspOf m' = rspOf m) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem W) (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : RtPre rt S σ m' := by
  obtain ⟨⟨hR, htop, hmap⟩, hinv, ⟨hlo, hld, hlm⟩, hsc, ⟨hgw, hgl, hgp⟩, hgo⟩ := h
  have hs : ∀ p, scratchRet m' S p → scratchRet m S p := fun p hp ↦ by
    unfold scratchRet at hp ⊢; rwa [hr] at hp
  exact ⟨⟨by rw [hr]; exact hR, by rw [hr]; exact htop, fun i hi ↦ by rw [hr]; exact hk _ (hmap i hi)⟩,
    rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun hW ↦ hown p hW hp,
    ⟨hlo, hld, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hlm b hb).1 i hi), (hlm b hb).2⟩⟩,
    fun p hp ↦ hsc p (hs p hp),
    ⟨fun l hl ↦ ⟨(hgw l hl).1.of_agree fun i hi ↦ hw _ (hgot l hl i hi), (hgw l hl).2⟩, hgl, hgp⟩,
    fun l hl i hi hs' ↦ hgo l hl i hi (hs _ hs')⟩

end

end ProverAsm.Runtime.Gap
