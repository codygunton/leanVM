module

public import ProverAsm.Runtime.X64.Topology.Inner.Vec
public import ProverAsm.Runtime.X64.Topology.Read.IoState

/-!
# What the read loop of `fs::read_to_string` takes, besides the kit

- `eff_hold`: a call that writes a block of its caller's, as one that takes the blocks and gives them back.
- `Ctx.osf_rd`, `Ctx.tab_rd`, `St.errno_rd`: `OS_FUNCTIONS`, std's table and `errno` as a walk's ranges.
- `Lf.own`: a walk leaves the runtime's bytes, on which the bound on `EINTR` depends (`Retries`).
- `St.errnoC`, `St.intrC`: the calls after a failure.
- `al_zero`: a flag in AL that is clear.
-/

namespace ProverAsm.Runtime.Topo.Inner

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff scratch_iff)
open ProverAsm.Runtime.Topo.Read (osf la OwnSame)

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' F d : Nat} {σ0 σ σ' : RtState} {tb e : BitVec 64}
  {take R L : List Blk} {gs : List (BitVec 64)} {m0 m m1 : MachineData}
  {ex : List (Nat × BitVec 64)} {ws : List (Nat × Nat × BitVec 64)} {G : BitVec 64 → Prop}

/-- **A call that writes only blocks of its caller's.** -/
theorem eff_hold (h : Eff rt S' σ σ' G [] [] m m1) (hG : ∀ p, G p → InBlks L p) : Eff rt S' σ σ' NoG L L m m1 := by
  refine ⟨rtPost_mono h.post (fun p hp ↦ hp.elim (fun h ↦ .inr (hG p h)) fun h ↦ absurd h not_inBlks_nil) fun _ h ↦ absurd h not_inBlks_nil,
    fun p hp ↦ (h.own p hp).imp id fun h ↦ h.imp id fun h ↦ absurd h not_inBlks_nil, fun R hR ↦ ?_,
    fun b hb p hp ↦ .inr (.inr ⟨b, hb, hp⟩), h.hole, h.df,
    fun b hb ↦ (h.new b hb).imp id fun hn p hp ↦ (hn p hp).imp id fun h ↦ h.imp id fun h ↦ absurd h not_inBlks_nil⟩
  obtain ⟨lk, hlk⟩ := h.live σ.live (.refl _)
  refine ⟨lk, hlk.trans ?_⟩
  rw [List.nil_append]
  refine (hR.append_left lk).trans ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right R

theorem osf_write : ((Kraken.label! hrkOsFunctions).toBitVec, 8) ∈ hrkWrites := by simp [hrkWrites]

/-- `OS_FUNCTIONS`, as a walk's range. -/
theorem Ctx.osf_rd (c : Ctx rt S F σ0 tb take R gs m0) (hk : KeptOff (Zone σ0 take m0) m0.dmem m.dmem) : RdOk S gs m0 m (osf, 8) :=
  let ⟨h1, h2⟩ := c.img_named (.inr (hrkRegions_write osf_write))
  c.rd_named hk (Nat.succ_pos 7) h1 h2

/-- Its bytes are the function's to write. -/
theorem osf_wr {p : BitVec 64} (h : InRange osf 8 p) : Wr S gs m0 p := .inr (.inr (.inl h))

/-- std's table of its functions, as a walk's range, with `is_interrupted` in it. -/
theorem Ctx.tab_rd (c : Ctx rt S F σ0 tb take R gs m0) (hB : Body rt σ0 take (Wr S gs m0) R m0 σ L m) :
    RdOk S gs m0 m (la hrkOsTable, 24) ∧
      WordAt m.dmem (la hrkOsTable + BitVec.ofNat 64 16) 8 (la hrkIsInterrupted).toNat := by
  obtain ⟨h1, h2⟩ := c.img_named (.inr (hrkRegions_read hrkReads_osTable))
  exact ⟨c.rd_named hB.kept (Nat.succ_pos 23) h1 h2,
    c.img_word hB (.inr hrkReads_osTable) (show 16 + 8 ≤ 24 by decide) c.keys.2.2.2.2.2.1.2.2.1⟩

/-- `errno`, as a walk's range. -/
theorem St.errno_rd (h : St rt S F σ0 take R gs m0 d σ L ex ws m) (c : Ctx rt S F σ0 tb take R gs m0)
    (he : ErrnoOwned σ m.dmem e) : RdOk S gs m0 m (e, 4) :=
  c.rd_zone (Nat.succ_pos 3) he.1 he.2.1 fun i hi ↦ h.body.own _ (he.2.2 i hi)

omit [Kraken.Labels] in
/-- Writes to the frame only miss the headers. -/
theorem missG_fr {lim : List (Nat × Nat × Nat)} (h : lim.all (fun q ↦ q.1 == 0) = true) : missG ws lim = true :=
  List.all_eq_true.mpr fun w _ ↦ List.all_eq_true.mpr fun q hq ↦ by
    have h1 := eq_of_beq (List.all_eq_true.mp h q hq)
    simp [h1]

/-- A flag in AL that is clear. -/
theorem al_zero {env : Env} {a : Sym} {c : SBool}
    (h : ((Sym.bin .merge .W8 a (.ite c (.lit 1) (.lit 0))).eval env).setWidth 8 = 0#8) : c.eval env = false := by
  have h1 := (Read.zero8 (env := env) (a := .bin .merge .W8 a (.ite c (.lit 1) (.lit 0)))).symm.trans Read.al_test
  rw [decide_eq_true h] at h1
  cases hc : c.eval env
  · rfl
  · rw [hc] at h1
    exact absurd h1 (by decide)

end

section
variable [Host] {rt : Runtime} {S S' F k j : Nat} {σ0 σ : RtState} {tb e : BitVec 64} {take R L : List Blk}
  {gs : List (BitVec 64)} {m0 m : MachineData} {ex ex' : List (Nat × BitVec 64)}
  {ws ws' : List (Nat × Nat × BitVec 64)} {st : MachineState}

/-- **A walk leaves the runtime's bytes.** -/
theorem Lf.own {Xs Rs : List Blk} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : Lf rt S F σ0 take R gs m0 σ L ex' ws' (wenv F m0 (hdr gs ++ Xs) Rs m ret) k lim m lf st)
    (c : Ctx rt S F σ0 tb take R gs m0) (hB : Body rt σ0 take (Wr S gs m0) R m0 σ L m)
    (hlo : limOk F ((hdr gs ++ Xs).map (·.2)) lim = true)
    (hX : ∀ x ∈ Xs, NoWrap x.1 x.2 ∧ ∀ p, InRange x.1 x.2 p → Wr S gs m0 p) : OwnSame σ m st.data := fun p hp ↦
  h.same p fun h' ↦ (c.wr.1 p (by
    rcases inLim hlo h' with h' | ⟨w, hw, h'⟩
    · have h1 := c.stk.1
      have h2 := c.hF
      refine .inl ((scratch_iff h1).mpr ?_)
      rw [fr_toNat c.stk c.hF] at h'
      omega
    · rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
        exact .inr (.inl ⟨g, hg, (Sym.inRange_iff (c.hs g hg).1.1.1.2.1).mpr h'⟩)
      · exact (hX w hw).2 p ((Sym.inRange_iff (hX w hw).1).mpr h'))).2 (hB.own p hp)

/-- **`__errno_location`**: RAX is `errno`'s address; the runtime's bytes and the function's blocks are kept. -/
theorem St.errnoC (h : St rt S F σ0 take R gs m0 0 σ L ex ws st.data) (c : Ctx rt S F σ0 tb take R gs m0)
    (hc : ErrnoLocationSpec rt S' e) (hS : F + S' ≤ S)
    (hpc : st.pc = Kraken.label! "__errno_location" ∧ retOf st.data = Host.addrOf (k + j))
    (hks : fsOk F (kept F ex) [] = true) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + j) ∧
        St rt S F σ0 take R gs m0 8 σ L ex ws st'.data) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ reg st'.data .rax = e ∧
      ErrnoOwned σ st'.data.dmem e ∧ OwnSame σ st.data st'.data ∧
      ∀ p, InBlks L p → st'.data.dmem.get? p = st.data.dmem.get? p) st := by
  have hok := h.call0 c hS
  have hst := hok.1.1.1
  refine (Spec.apply (hc σ) hpc.1 hok.1).mono fun st' ⟨g1, g2, g3, g4, g5, g6⟩ ↦ ?_
  have e' := Eff.of_scratch hok g3.2.2 g3.1 g3.2.1 g6
  have hG : ∀ p, NoG p → CallG F gs m0 [] [] p := fun _ h ↦ h.elim
  refine ⟨⟨g1.trans hpc.2, h.call c hS e' g2 (L' := L) (.refl _) [] [] hG ex ws hks rfl
    (List.all_eq_true.mpr fun _ _ ↦ rfl) (fun _ h ↦ h) fun _ h ↦ h⟩, g3.2.1, g4, g5, fun p hp ↦ g3.1 p fun hs ↦ ?_,
    fun p hp ↦ h.call_blk c hS e' hG hks rfl hp not_inBlks_nil⟩
  refine hok.1.1.2.2.2.1 p ?_ hp
  rw [scratch_iff hst.1] at hs
  rw [scratchRet_iff hst.1 hst.2.1]
  omega

/-- **`is_interrupted`**: AL says whether EDI is `EINTR`; nothing else changes. -/
theorem St.intrC {ki : Nat} (h : St rt S F σ0 take R gs m0 0 σ L ex ws st.data)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (c : Ctx rt S F σ0 tb take R gs m0)
    (hpc : st.pc = Kraken.label! hrkIsInterrupted ∧ retOf st.data = Host.addrOf (k + j)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + j) ∧
        St rt S F σ0 take R gs m0 8 σ L ex ws st'.data) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem ∧
      ((reg st'.data .rax).setWidth 8 = 0#8 ↔ (reg st.data .rdi).setWidth 32 ≠ 4#32)) st := by
  refine Read.intr_ok hi hpc.1 (h.call0 c (S' := 0) c.hF).1.1.1 fun st3 g1 g2 g3 g4 g5 g6 ↦ .done _ ?_
  have hr : ∀ r, calleeSaved r = true → reg st3.data r = reg st.data r := fun r hr ↦
    g4 r (fun h ↦ by subst h; cases hr) fun h ↦ by subst h; cases hr
  exact ⟨⟨g1.trans hpc.2, h.body.congr g3, ⟨by rw [g2, h.rsp0], fun q hq ↦ by rw [g3]; exact h.frm.saved q hq,
    fun _ h ↦ (nomatch h), g5.trans h.frm.df⟩, (hr .rbp rfl).trans h.rbp, fun q hq ↦ by rw [g3]; exact h.wds q hq⟩,
    hr, g3, g6⟩

end

end

end ProverAsm.Runtime.Topo.Inner
