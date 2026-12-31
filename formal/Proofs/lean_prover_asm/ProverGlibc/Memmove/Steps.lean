module

public import ProverGlibc.Memmove.At
public import ProverGlibc.Scalar
import ProverAsm.Heavy

/-!
# Scalar moves and `rep movsb` in a block

`At.sload`, `At.sstore`: one scalar load or store. `At.movsb`: `rep movsb` from the offset `a` to the end. `At.done1`: a return without `vzeroupper`.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

@[expose] public section

/-- The registers that a block may overwrite. -/
def scratch (r : Reg64) : Bool := !(calleeSaved r || r == .rax || r == .rsp)

/-- `ret`. -/
def ret1 : List Directive := (code.drop 30).take 1

end

public section

variable {m : MachineData}

theorem HoldsR.congr {F : Frame} {g g' : Reg64s} {r : Reg64} {w : Width} {o : Int} (h : HoldsR F g r w o) (hg : g'.get64 r = g.get64 r) : HoldsR F g' r w o := fun i hi ↦ by
  have : lowz g' r w = lowz g r w := by unfold lowz; rw [get_low, get_low, hg]
  rw [this]; exact h i hi

theorem allOf_of_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, allOf_of_mem fun x hx ↦ h x (List.mem_cons_of_mem a hx)⟩

/-- The registers' roles that a write of the registers `rs` leaves. -/
theorem Roles.Ok.keep {F : Frame} {g g' : Reg64 → BitVec 64} {ρ ρ' : Roles} (h : ρ.Ok F g) (rs : List Reg64) (hg : ∀ q, q ∉ rs → g' q = g q)
    (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all rs fun q ↦ decide (p.1 ≠ q)) = ρ') : ρ'.Ok F g' := by
  subst hρ
  refine allOf_of_mem fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
  rw [hg p.1 (fun h ↦ by simpa using List.all_eq_true.mp h2 _ h)]
  exact mem_of_allOf h h1

theorem Track.keep {m1 m2 : MachineData} (h : Track m m1) (rs : List Reg64) (hs : rs.all scratch = true) (hg : ∀ q, q ∉ rs → m2.regs.get64 q = m1.regs.get64 q) (hdf : m2.df = m1.df) :
    Track m m2 := by
  have hs : ∀ q, scratch q = false → q ∉ rs := fun q hq hm ↦ by rw [List.all_eq_true.mp hs q hm] at hq; cases hq
  exact ⟨(hg _ (hs _ rfl)).trans h.rax, (hg _ (hs _ rfl)).trans h.rsp, fun r hr ↦ (hg _ (hs _ (by simp [scratch, hr]))).trans (h.saved r hr), hdf.trans h.df⟩

variable [Host] {k i : Nat} {ρ ρ' : Roles} {V : OHeld} {C : Int → Prop} {st : MachineState} {R : MachineState → Prop}

theorem one_at (hp : Placed code k) {d : Directive} (hd : code[i]? = some d) : [d].IsInfixAt Host.prog (k + i) := by
  have : [d].IsInfixAt code i := List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
    obtain rfl : j = 0 := by simpa using hj
    exact hd
  exact this.trans hp.1 (by simp)

/-- **A scalar load**, before any store. -/
theorem At.sload (h : At m k i ρ V C st) (hp : Placed code k) (he : Entry m) {w : Width} {r : Reg64} {a : Adr} {o : Int} (hs : code[i]?.bind sop = some (.load w r a))
    (ha : a.val ρ = some (.src o)) (h0 : 0 ≤ o) (hn : o + w.bytes ≤ (F m).n) (hC : ∀ j, ¬ C j) (hr : scratch r = true) (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [r] fun q ↦ decide (p.1 ≠ q)) = ρ')
    (hR : ∀ st', At m k (i + 1) ρ' V C st' → (∀ q, q ≠ r → st'.data.regs.get64 q = st.data.regs.get64 q) → st'.data.status = st.data.status → HoldsR (F m) st'.data.regs r w o →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨d0, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  have hA := Adr.at_eq h.roles ha
  refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ At m k (i + 1) ρ' V C s ∧ (∀ q, q ≠ r → s.data.regs.get64 q = d0.regs.get64 q) ∧
      s.data.status = d0.status ∧ HoldsR (F m) s.data.regs r w o)
    (sload_all hs (by rw [hA]; exact h.inv.inv.mapped (mapped_at he.ok.mapS h0 hn)) _ _ fun m' hk hm hg hv ↦ ?_)) fun s hs ↦ hR s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hg' : ∀ q, q ∉ [r] → m'.regs.get64 q = d0.regs.get64 q := fun q hq ↦ hg q (by simpa using hq)
  refine ⟨⟨rfl, h.tr.keep [r] (by simp [hr]) hg' hk.df, Roles.Ok.keep h.roles [r] hg' hρ, h.inv.quiet ⟨hm, fun q ↦ by rw [hk.zmms], hk.df⟩⟩, hg, hk.status, fun i hi ↦ ?_⟩
  rw [hv i hi, hA, h.inv.inv.same _ fun ⟨j, hj, _⟩ ↦ hC j hj]
  rfl

/-- **A scalar store.** -/
theorem At.sstore (h : At m k i ρ V C st) (hp : Placed code k) (he : Entry m) {w : Width} {r : Reg64} {a : Adr} {o : Int} (hs : code[i]?.bind sop = some (.store w a r))
    (ha : a.val ρ = some (.dst o)) (h0 : 0 ≤ o) (hn : o + w.bytes ≤ (F m).n) (hv : HoldsR (F m) st.data.regs r w o)
    (hR : ∀ st', At m k (i + 1) ρ V (fun j ↦ C j ∨ (o ≤ j ∧ j < o + w.bytes)) st' → st'.data.regs = st.data.regs → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨d0, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  have hA := Adr.at_eq h.roles ha
  refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ At m k (i + 1) ρ V (fun j ↦ C j ∨ (o ≤ j ∧ j < o + w.bytes)) s ∧ s.data.regs = d0.regs)
    (sstore_all hs (by rw [hA]; exact h.inv.inv.mapped (mapped_at he.ok.mapD h0 hn)) _ _ fun m' hk hm hd ↦ ?_)) fun s hs ↦ hR s hs.1 hs.2
  rw [hA] at hd
  exact ⟨⟨rfl, h.tr.keep [] rfl (fun q _ ↦ by rw [hm]) hk.df, by rw [hm]; exact h.roles, h.inv.write he.ok (fun q ↦ by rw [hk.zmms]) h0 hn hv hd⟩, hm⟩

/-- **`rep movsb`** from the offset `a` to the end. -/
theorem At.movsb (h : At m k i ρ V C st) (hp : Placed code k) (he : Entry m) (hd : code[i]? = some repMovsb) (hf : (F m).D.toNat < (F m).S.toNat ∨ (F m).S.toNat + (F m).n ≤ (F m).D.toNat)
    (hC : ∀ j, ¬ C j) {a : Nat} (ha : a ≤ (F m).n) (hsi : st.data.regs.get64 .rsi = (F m).S + BitVec.ofInt 64 a) (hdi : st.data.regs.get64 .rdi = (F m).D + BitVec.ofInt 64 a)
    (hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 ((F m).n - a)) (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [Reg64.rsi, .rdi, .rcx] fun q ↦ decide (p.1 ≠ q)) = ρ')
    (hR : ∀ st', At m k (i + 1) ρ' V (fun j ↦ (a : Int) ≤ j ∧ j < (F m).n) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨d0, pc⟩ := st
  obtain rfl : pc = _ := h.pc
  have hn : (F m).n < 2 ^ 64 := (reg m .rdx).isLt
  dsimp only at hsi hdi hcx
  have hc : (d0.regs.get64 .rcx).toNat = (F m).n - a := by
    rw [hcx]
    exact Nat.mod_eq_of_lt (show (F m).n - a < 2 ^ 64 by omega)
  refine Eventually.bind (Host.eventually_of_interp (one_at hp hd) (post := fun s ↦ At m k (i + 1) ρ' V (fun j ↦ (a : Int) ≤ j ∧ j < (F m).n) s)
    (movsb_all (m := d0) he.ok hf (h.tr.df.trans he.df) (Int.natCast_nonneg a) (by omega) hsi hdi (h.inv.conv (fun _ _ h ↦ h) fun j ↦ ⟨fun h ↦ h.elim, fun h ↦ hC j h⟩) _ _ fun m' hk hI ↦ ?_)) fun s hs ↦ hR s hs
  have hg' : ∀ q, q ∉ [Reg64.rsi, .rdi, .rcx] → m'.regs.get64 q = d0.regs.get64 q := fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    exact hk.regs q hq.1 hq.2.1 hq.2.2
  exact ⟨rfl, h.tr.keep _ (by decide) hg' hk.df, Roles.Ok.keep h.roles _ hg' hρ, hI.conv (fun _ _ h ↦ h) fun j ↦ by omega⟩

/-- **The return without `vzeroupper`.** -/
theorem At.done1 (h : At m k i ρ V C st) (hp : Placed code k) (he : Entry m) (hi : (code.drop i).take 1 = ret1) (hC : ∀ j : Int, 0 ≤ j → j < (F m).n → C j) :
    Eventually (step1 Host.exe) (Post m) st :=
  ret_all (ds := ret1) (S' := sEnd) hp hi (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide) he h.pc h.tr h.inv hC

end

end ProverGlibc.Memmove
