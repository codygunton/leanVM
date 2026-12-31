module

public import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Text.Memmove
import ProverAsm.Heavy

/-!
# 32 to 256 bytes

The code loads the first and the last vectors of the source, all before the first store, and stores them; they overlap where the length is no multiple.

- `entry_big`: from the entry with at least 32 bytes to the head state after the first load.
- `big_6`: from there, at most 64 bytes are copied, and more reach the second head (index 61).
- `big_65`: 65 to 256 bytes are copied.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

public section

sym_walk w0 := run code jt [5, 15] 0 gprInit
sym_walk w6 := run code jt [8, 61] 6 gprInit
sym_walk w66 := run code jt [51, 68] 66 gprInit
vec_ops o5 := code 5 1
vec_ops o8 := code 8 3
vec_ops o65 := code 65 1
vec_ops o51 := code 51 6
vec_ops o68 := code 68 14

variable [Host] {k : Nat} {m : MachineData}

theorem entry_big (hp : Placed code k) (he : Entry m) (hsmall : ∀ st : MachineState, st.pc = Host.addrOf (k + 15) → Track m st.data → (ρ0 m).Ok (F m) st.data.regs.get64 →
      st.data.dmem = m.dmem → (F m).n < 32 → Eventually (step1 Host.exe) (Post m) st)
    (hbig : ∀ st, Big m k 6 st → Eventually (step1 Host.exe) (Post m) st) : Eventually (step1 Host.exe) (Post m) ⟨m, Host.addrOf k⟩ := by
  have hρ : ∀ {st' : MachineState} (hm : Match (Env.ofMachine m []) w0.S0 st'.data), (ρ0 m).Ok (F m) st'.data.regs.get64 := fun hm ↦
    ⟨(hm.regs .rdi _ rfl).trans (BitVec.add_zero _).symm, (hm.regs .rsi _ rfl).trans (BitVec.add_zero _).symm,
      (hm.regs .rdx _ rfl).trans (by show _ = BitVec.ofInt 64 (((reg m .rdx).toNat : Nat) : Int); rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl), trivial⟩
  have ht : ∀ {st' : MachineState} (hm : Match (Env.ofMachine m []) w0.S0 st'.data) (hq : Quiet m st'.data), Track m st'.data := fun hm hq ↦
    ⟨hm.regs .rax _ rfl, hm.regs .rsp _ rfl, fun r hr ↦ hm.regs r (.reg r) (by cases r <;> first | rfl | cases hr), hq.df⟩
  refine walk0 (st := ⟨m, Host.addrOf k⟩) hp w0 (by decide) ⟨trivial, trivial, trivial⟩ rfl ⟨fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, trivial⟩
  · have hc := h'.2.1.1
    dsimp only at hc
    rw [jb_eval, decide_eq_true_eq] at hc
    exact hsmall _ h'.2.2 (ht h'.1 hq) (hρ h'.1) hq.dmem hc
  · have hc := h'.2.1.1
    dsimp only at hc
    rw [jb_eval, decide_eq_false_iff_not] at hc
    have hn : 32 ≤ (F m).n := Nat.not_lt.mp hc
    obtain ⟨d, pc⟩ := st'
    obtain rfl : pc = _ := h'.2.2
    refine ops_then (n := 1) hp o5.eq rfl he.ok (.inl rfl) (hρ h'.1) (OInv.start (F m) d hq.dmem) ?_ fun m' hs hI ↦ ?_
    · offsets [o5, ρ0]
      omega
    · refine hbig _ ⟨rfl, (ht h'.1 hq).sameRegs hs, ?_, hI.conv ?_ fun j ↦ ?_, ?_, hn⟩
      · rw [hs.1]; exact hρ h'.1
      · intro r p h
        offsets [o5, ρ0]
        unfold V0 at h
        split at h
        · next e => subst e; exact h
        · cases h
      · offsets [o5]
      · exact Std.ExtHashMap.ext_getElem? fun p ↦ by
          have := hI.inv.same p (by offsets [o5, copiedAt]; rintro ⟨_, h, _⟩; exact h)
          rwa [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?] at this

theorem big_6 (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Big m k 6 st) (h61 : ∀ st', Big m k 61 st' → 64 < (F m).n → Eventually (step1 Host.exe) (Post m) st') :
    Eventually (step1 Host.exe) (Post m) st := by
  refine walk0 hp w6 (by decide) ⟨trivial, trivial, trivial⟩ h.pc ⟨fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, trivial⟩
  · have hc := h'.2.1.1
    dsimp only at hc
    rw [ja_eval, decide_eq_true_eq] at hc
    refine h61 _ (h.walk rfl h'.1 hq (by decide) h'.2.2) ?_
    rw [← h.rdx]
    exact hc
  · have hc := h'.2.1.1
    dsimp only at hc
    rw [ja_eval, decide_eq_false_iff_not] at hc
    have hb := h.walk rfl h'.1 hq (by decide) h'.2.2
    have hn : (F m).n ≤ 64 := by rw [← h.rdx]; exact Nat.not_lt.mp hc
    have hn32 := h.n32
    obtain ⟨d, pc⟩ := st'
    obtain rfl : pc = _ := hb.pc
    refine ops_then (n := 3) hp o8.eq rfl he.ok (.inl rfl) hb.roles hb.inv ?_ fun m' hs hI ↦ ?_
    · offsets [o8, ρ0, V0]
      omega
    · refine finish hp (by decide +kernel) he.toCall rfl (hb.tr.sameRegs hs) hI fun j h0 h1 ↦ ?_
      offsets [o8, ρ0]
      omega

/-- 65 to 256 bytes. -/
theorem big_65 (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Big m k 65 st) (h64 : 64 < (F m).n) (h256 : (F m).n ≤ 256) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  refine ops_then (n := 1) hp o65.eq rfl he.ok (.inl rfl) h.roles h.inv ?_ fun m1 hs hI ↦ ?_
  · offsets [o65, ρ0]
    omega
  have hr1 : (ρ0 m).Ok (F m) m1.regs.get64 := by rw [hs.1]; exact h.roles
  refine walk0 hp w66 (by decide) ⟨trivial, trivial, trivial⟩ rfl ⟨fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, trivial⟩
  all_goals
    have hc := h'.2.1.1
    dsimp only at hc
    rw [jbe_eval] at hc
    replace hc : decide ((m1.regs.get64 .rdx).toNat ≤ 128) = _ := hc
    rw [show (m1.regs.get64 .rdx) = d.regs.get64 .rdx by rw [hs.1], h.rdx] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    have ht := (h.tr.sameRegs hs).walk rfl h'.1 (by decide) hq.df
    have hr : (ρ0 m).Ok (F m) st'.data.regs.get64 := ⟨(h'.1.regs .rdi _ rfl).trans hr1.1, (h'.1.regs .rsi _ rfl).trans hr1.2.1, (h'.1.regs .rdx _ rfl).trans hr1.2.2.1, trivial⟩
    have hI' := hI.quiet hq
    obtain ⟨d', pc⟩ := st'
    obtain rfl : pc = _ := h'.2.2
  · refine ops_then (n := 6) hp o51.eq rfl he.ok (.inl rfl) hr hI' ?_ fun m' hs hI ↦ ?_
    · offsets [o65, o51, ρ0, V0]
      omega
    · refine finish hp (by decide +kernel) he.toCall rfl (ht.sameRegs hs) hI fun j h0 h1 ↦ ?_
      offsets [o65, o51, ρ0]
      omega
  · refine ops_then (n := 14) hp o68.eq rfl he.ok (.inl rfl) hr hI' ?_ fun m' hs hI ↦ ?_
    · offsets [o65, o68, ρ0, V0]
      omega
    · refine finish hp (by decide +kernel) he.toCall rfl (ht.sameRegs hs) hI fun j h0 h1 ↦ ?_
      offsets [o65, o68, ρ0]
      omega

end

end ProverGlibc.Memmove
