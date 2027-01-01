module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverX64V3Clmul.Shim.StartK.FromUtf8
public import ProverAsm.Runtime.X64.Topology.HashSet.RehashEnd
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoKit
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public import ProverX64V3Clmul.Shim.Start.Callees
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `perf_cores`: the calls in the lines of `/proc/self/cgroup`

`Cr.utf8`: `from_utf8` of a part of a buffer; `Cr.bcmpAny`; `Cr.cpy`: `memcpy` of a part of a buffer into a new block.
`Utf8TagSpec` is `from_utf8`'s contract with its result's tag, `0` or `1`: `perf_cores` tests the tag's low byte only.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)
open ProverX64V3Clmul.Shim (utf8WidthLabel utf8WidthBytes)
open ProverX64V3Clmul.Shim.StartK (FromUtf8Pre FromUtf8Post)
open ProverX64V3Clmul.Shim.Start (out)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)

@[expose] public section

/-- **`core::str::from_utf8`**, with the tag. Proved in `Cgroup/Utf8.lean`. -/
def Utf8TagSpec [Host] (S : Nat) : Prop :=
  ∀ bs, Spec (Kraken.label! ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel) (FromUtf8Pre S bs)
    (fun m m' ↦ FromUtf8Post S bs m m' ∧
      (ProverAsm.Model.End.fieldOf m'.dmem (out m) 0 = 0 ∨ ProverAsm.Model.End.fieldOf m'.dmem (out m) 0 = 1))

/-- The state of a walk that loads the constants of the comma scan. -/
def constS : SState :=
  wst [840, 16, 16] [1, 2] [(.rsp, .ptr 0 8)] [(".LCPI584_0", 1), (".LCPI584_1", 2)] [] []
    [(.bin .and .W64 (.ptr 1 0) (.lit 15), 1), (.bin .and .W64 (.ptr 2 0) (.lit 15), 1)]

/-- Its read-only ranges. -/
abbrev constR [Kraken.Labels] : List Blk :=
  [((Kraken.label! ".LCPI584_0").toBitVec, 16), ((Kraken.label! ".LCPI584_1").toBitVec, 16)]

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
  {m0 m m1 : MachineData} {ex : List (Nat × BitVec 64)} {G : BitVec 64 → Prop}

/-- **A call that writes the blocks `L` of its caller, and `G`**, and nothing of the runtime's. -/
theorem eff_writes (h : CallOk rt S' σ L m) (hG : ∀ p, G p → (m.dmem.get? p).isSome ∧ ¬ Zone σ L m p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ G (gotAddr l + BitVec.ofNat 64 i)) (hsv : Saved m m1)
    (hs : SameOutside m.dmem m1.dmem fun p ↦ scratch m S' p ∨ G p ∨ InBlks L p) (hd : m1.df = false) :
    Eff rt S' σ σ G L L m m1 := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨R', hR⟩, h4⟩ := h
  have hsc : ∀ p, scratch m S' p → scratchRet m S' p := fun p hp ↦ by
    have h5 := h1.1.1
    rw [scratch_iff h5] at hp
    rw [scratchRet_iff h5 h1.1.2.1]
    omega
  have hW : WrOk σ L m fun p ↦ scratch m S' p ∨ G p := ⟨fun p hp ↦ hp.elim
    (fun hp ↦ ⟨stackOk_mapped h1.1 (hsc p hp), zone_off_stack h1 h4 (hsc p hp)⟩) (hG p),
    fun l hl i hi hp ↦ hp.elim (fun hp ↦ h1.2.2.2.2.2 l hl i hi (hsc _ hp)) (hg l hl i hi)⟩
  exact ((Body.start h1 hR).write hW hsv.2 hs fun p hp ↦ hp.elim (fun h ↦ .inl (.inl h)) fun hp ↦
    hp.elim (fun h ↦ .inl (.inr h)) .inr).eff hR (.refl _) (fun _ h ↦ h) hsv.1 hd

omit [Kraken.Labels] in
/-- The stack of a call does not wrap around. -/
theorem stack_noWrap (h : StackOk m S') : NoWrap (rspOf m - BitVec.ofNat 64 S') (S' + 8) := by
  have h1 := h.1
  have h2 := h.2.1
  unfold NoWrap
  rw [toNat_sub_of_le h1]
  omega

/-- **The table of the widths of UTF-8 sequences** at a callee's entry. -/
theorem Cr.widths (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) :
    ProverAsm.Statement.TablesAt m S' [(utf8WidthLabel, utf8WidthBytes)] := by
  have hr : ((Kraken.label! utf8WidthLabel).toBitVec, 256) ∈ topoImageReads :=
    topoReads_lab (l := utf8WidthLabel) (n := 256) (by decide +kernel)
  obtain ⟨h1, h2, h3⟩ := h.imgC he hS hr
  have hl : utf8WidthBytes.length = 256 := by decide +kernel
  have hb : BytesAt m0.dmem (Kraken.label! utf8WidthLabel).toBitVec utf8WidthBytes := by
    have h4 := he.img.2.2.2.2.2.2.2.2.2.2.1
    rwa [show topoUtf8Widths = utf8WidthBytes by decide +kernel] at h4
  intro t ht
  rw [List.mem_singleton] at ht
  subst ht
  refine ⟨⟨fun i hi ↦ ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (he.img_get h.body hr (i := i) (hl ▸ hi)).trans (hb i hi)
  · rw [show ProverAsm.Statement.tableAlign utf8WidthLabel = 1 by decide +kernel]
    exact Nat.mod_one _
  · show Mapped _ _ utf8WidthBytes.length
    rw [hl]
    exact h1
  · show NoWrap _ utf8WidthBytes.length
    rw [hl]
    exact h2
  · show Apart _ utf8WidthBytes.length (rspOf m - BitVec.ofNat 64 S') (S' + 8)
    rw [hl]
    exact apart_of_off (by decide) (by omega) h2 (stack_noWrap (h.callPre he hS).1.1) fun i hi ↦ (h3 i hi).2

end

section
variable [Host] {rt : Runtime} {S k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk} {m0 : MachineData}
  {ex ex' : List (Nat × BitVec 64)} {st : MachineState}

/-- **A walk that reads one of the runtime's GOT slots**, and writes its frame only. -/
theorem Cr.stepSlot {l : Label} {cuts : List Nat} {i j : Nat} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (slotS l) = some lv) (hl : l ∈ runtimeSyms) (he : Ent rt S σ0 tb m0)
        (hS : fsz ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ L ex st.data) (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz [] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [] [(gotAddr l, 8)] st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  Cr.step hp hw he hS hC [] [(gotAddr l, 8)] hpc hj rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hC.body.at_ hl) .nil (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩
          (fun w hw ↦ by
      rw [List.mem_singleton] at hw; subst hw
      exact slot_known hC.body.at_ hl) trivial trivial lim hlim hlo hsub hms (fun _ h ↦ nomatch h) cont

/-- **A walk that loads the constants of the comma scan**, and writes nothing. -/
theorem Cr.stepC {cuts : List Nat} {i : Nat} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i constS = some lv) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ L ex st.data) (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo 0 lv = true)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S []) = true) (hsub : ∀ q ∈ ex', q ∈ ex)
    (hms : missOk (kept ex') [] = true) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [] constR st.data (Host.addrOf (k + 0)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st := by
  have a0 : (Kraken.label! ".LCPI584_0").toBitVec.toNat % 2 ^ 4 = 0 := he.img.2.2.2.2.1 _ (by simp [topoAligned16])
  have a1 : (Kraken.label! ".LCPI584_1").toBitVec.toNat % 2 ^ 4 = 0 := he.img.2.2.2.2.1 _ (by simp [topoAligned16])
  refine Cr.step hp hw he hS hC [] constR hpc hj rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ ?_) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial
    ⟨aligned_bound (k := 4) (by decide) a0, aligned_bound (k := 4) (by decide) a1, trivial⟩ [] hlim rfl hsub hms
    (fun _ h ↦ nomatch h) cont
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact he.img_win hC.body.kept (own_img (by simp [topoImageOwn])) (Nat.succ_pos 15)
  · exact he.img_win hC.body.kept (own_img (by simp [topoImageOwn])) (Nat.succ_pos 15)

end

section
variable [Host] {rt : Runtime} {S S' k j : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
  {m0 : MachineData} {ex ex' : List (Nat × BitVec 64)} {st : MachineState} {p q : BitVec 64} {cap n o : Nat}

/-- **`from_utf8`** of the `n` bytes at `o` in a buffer, its result at `320(%rsp)`: a tag, and the text if the tag's low
byte is `0`. -/
theorem Cr.utf8 (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (he : Ent rt S σ0 tb m0) (hu : Utf8TagSpec S')
    (h24 : 24 ≤ S') (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel ∧
      retOf st.data = Host.addrOf (k + j)) (hb : ∀ b ∈ bufBlk p cap, b ∈ L) (hn : o + n ≤ cap)
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 328) (hsi : reg st.data .rsi = p + BitVec.ofNat 64 o)
    (hdx : (reg st.data .rdx).toNat = n) (hsub : ∀ x ∈ ex', x ∈ ex) (hks : keptOk ex' = true)
    (hms : missOk (kept ex') [(0, 328, 328 + 24)] = true) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S k σ0 tb R m0 ex' j L st' ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      ∃ w, WordAt st'.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 8 w ∧ (w = 1 ∨
        WordAt st'.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 336) 8 (p + BitVec.ofNat 64 o).toNat ∧
          WordAt st'.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 344) 8 n)) st := by
  have hcp := h.callPre he hS
  have hst := hcp.1.1
  have hO := h.outOk he hS (o := 328) (n := 24) (by decide) (by decide)
  obtain ⟨⟨b1, b2, b3⟩, b4⟩ := h.bufC he hS hb hn
  have hsn := stack_noWrap hst
  have hlen : (NativeRustcX64.bytesOf st.data.dmem (p + BitVec.ofNat 64 o) n).length = n := by
    simp [NativeRustcX64.bytesOf]
  have hbytes : BytesAt st.data.dmem (p + BitVec.ofNat 64 o)
      (NativeRustcX64.bytesOf st.data.dmem (p + BitVec.ofNat 64 o) n) := fun i hi ↦ by
    rw [hlen] at hi
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (b1 i hi)
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hx, Option.getD_some]
  refine (Spec.apply (hu (NativeRustcX64.bytesOf st.data.dmem (p + BitVec.ofNat 64 o) n)) hpc.1 ⟨h.fr.df, hst, h24, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.widths he hS⟩).mono fun st' ⟨h1, h2, ⟨h3, h4, h5, _, _, h6⟩, h7⟩ ↦ ?_
  · show Mapped _ (reg st.data .rdi) 24
    rw [hdi]; exact hO.1.1
  · show NoWrap (reg st.data .rdi) 24
    rw [hdi]; exact hO.1.2.1
  · show Apart (reg st.data .rdi) 24 _ _
    rw [hdi]
    exact apart_of_off (by decide) (by omega) hO.1.2.1 hsn fun i hi ↦ (hO.1.2.2 i hi).2
  · rw [hsi]; exact hbytes
  · rw [hlen, hdx]
  · rw [hlen]; exact b4
  · rw [hlen, hsi]; exact b2
  · intro h0
    rw [hlen, hsi]
    exact apart_of_off (hlen ▸ List.length_pos_iff.mpr h0) (by omega) b2 hsn fun i hi ↦ (b3 i hi).2
  · have hs : SameOutside st.data.dmem st'.data.dmem
        (fun x ↦ InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 24 x ∨ scratch st.data S' x) := by
      rw [← hdi]
      exact h5
    have e := eff_writes (rt := rt) (σ := σ) (G := InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 24) (L := [])
      (h.callOk he hS (.refl _)) (fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := inRange_off hx
        exact ⟨hO.1.1 i hi, fun hz ↦ hz.elim (hO.1.2.2 i hi).1 fun hz ↦
          hz.elim (not_isNone_of_isSome (hO.1.1 i hi)) not_inBlks_nil⟩) hO.2 h3
      (fun x hx ↦ hs x fun h' ↦ hx (h'.elim (fun h' ↦ .inr (.inl h')) .inl)) h4
    have hC := h.ioCall he hS (o := 328) (n := 24) (by decide) e h2 (L' := L) (.refl _) (fun _ h ↦ .inl h) hsub hks hms
    have hw : ∀ i v, i < 3 → ProverAsm.Model.End.fieldOf st'.data.dmem (reg st.data .rdi) i = v →
        WordAt st'.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 (328 + 8 * i)) 8 v := fun i v hi hv ↦ by
      refine ⟨(hC.frameRd he (Nat.le_trans (Nat.le_add_right _ _) hS) (show 328 + 8 * i + 8 ≤ fsz + 8 by
        have : fsz = 832 := rfl
        omega)).1, ?_⟩
      rw [← addr_add, ← hdi]
      exact hv
    refine ⟨⟨h1.trans hpc.2, σ, hC⟩, h3.1, _, hw 0 _ (by decide) rfl, h7.symm.imp id fun h0 ↦ ?_⟩
    obtain ⟨f1, f2⟩ := h6 h0
    rw [hsi] at f1
    rw [hlen] at f2
    exact ⟨hw 1 _ (by decide) f1, hw 2 _ (by decide) f2⟩

/-- **`bcmp`** of two readable ranges. The direction flag is clear at both ends. -/
theorem Cr.bcmpAny (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (he : Ent rt S σ0 tb m0) (hb : BcmpSpecDf S')
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! "bcmp" ∧ retOf st.data = Host.addrOf (k + j))
    (hdi : Rd st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat)
    (hsi : Rd st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat) (hks : keptOk ex = true) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S k σ0 tb R m0 ex j L st' ∧
      ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) st := by
  have hcp := h.callPre he hS
  refine (hb.call_keeps hpc.1 ⟨hcp.1.1, hdi.1, hsi.1, hdi.2, hsi.2⟩ (by call_rule h.fr.df)).mono
    fun st' ⟨⟨h1, h2, _, h3, h4⟩, h5⟩ ↦ ⟨⟨h1.trans hpc.2, σ, h.call he hS (eff_scratch hcp ⟨h3, h4⟩ (h5.trans h.fr.df))
        h2
      (L' := L) (.refl _) (fun _ h ↦ h.elim) (fun _ h ↦ h) hks fun _ _ _ _ h ↦ h⟩, h4.1⟩

/-- **`memcpy`** of the `n` bytes at `o` in a buffer into the block at `q`. -/
theorem Cr.cpy (h : Cr rt S σ0 tb R m0 0 σ ((q, n) :: L) ex st.data) (he : Ent rt S σ0 tb m0) (hc : MemcpySpec rt S')
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! "memcpy" ∧ retOf st.data = Host.addrOf (k + j)) (h0 : 0 < n)
    (hb : ∀ b ∈ bufBlk p cap, b ∈ L) (hn : o + n ≤ cap) (hdi : reg st.data .rdi = q)
    (hsi : reg st.data .rsi = p + BitVec.ofNat 64 o) (hdx : (reg st.data .rdx).toNat = n) (hks : keptOk ex = true) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S k σ0 tb R m0 ex j ((q, n) :: L) st' ∧
      ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) st := by
  have hok := h.callOk he hS (tk := (q, n) :: L) (L' := []) (by rw [List.append_nil])
  have hst := hok.1.1.1
  have hd := h.body.blk (j := fsz) he.pre no_blk h.rsp0 hS List.mem_cons_self
  have hs := (h.bufC he hS (fun b hx ↦ List.mem_cons_of_mem _ (hb b hx)) hn).1
  have hm : (p, cap) ∈ L := hb _ (by
    rw [bufBlk, ite_eq_right (by omega)]
    exact List.mem_singleton_self _)
  -- The two blocks are apart.
  obtain ⟨L1, hL1⟩ := List.append_of_mem hm
  obtain ⟨L2, hL2⟩ := hL1
  have hap : Apart q n p cap := Rehash.blk_apart (L' := L1 ++ L2) (h.body.leak (tk := []) (L' := (q, n) :: (p, cap) ::
    (L1 ++ L2)) (by rw [hL2]; exact List.perm_middle.cons _))
  have hw := hs.2.1
  have hbw := (h.bufRd (o := 0) (n := cap) (fun b hx ↦ List.mem_cons_of_mem _ (hb b hx)) (by omega)).2
  rw [BitVec.add_zero] at hbw
  have ho : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := by
    unfold NoWrap at hbw
    exact toNat_add_of_lt (by omega)
  have hap' : Apart q n (p + BitVec.ofNat 64 o) n := by
    unfold Apart at hap ⊢
    omega
  refine (Spec.apply hc hpc.1 ⟨⟨StackOk.mono hst (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hst, .of_rt (.of hok.1.2.2 h.fr.df) hok.1.1 fun z hz ↦ by
    rw [hdi, hdx] at hz
    obtain ⟨i, hi, rfl⟩ := inRange_off hz
    exact hok.1.1.2.2.1.1 _ (h.body.mem_live List.mem_cons_self) i hi⟩).mono
    fun st' ⟨h1, h2, h3, h4⟩ ↦ ?_
  · rw [hdi, hdx]; exact hd.1
  · rw [hsi, hdx]; exact hs.1
  · rw [hdi, hdx]; exact hd.2.1
  · rw [hsi, hdx]; exact hw
  · rw [hdi, hsi, hdx]; exact hap'
  · rw [hdi, hdx]
    have hr := hst.2.1
    have h5 := hst.1
    refine (apart_of_off (by decide) h0 hr hd.2.1 fun i hi hq ↦ hok.2.2 _ ⟨_, List.mem_cons_self, hq⟩ ?_).symm
    rw [scratchRet_iff h5 hr, toNat_add_of_lt (by omega)]
    omega
  obtain ⟨hsv, hsm⟩ := memcpy_same h3
  rw [hdi, hdx] at hsm
  have e := eff_writes (G := NoG) hok (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) hsv (fun x hx ↦ hsm x fun h' ↦
    hx (h'.imp id fun h' ↦ .inr ⟨_, List.mem_cons_self, h'⟩)) h4
  have hC := h.call he hS e h2 (L' := []) (by rw [List.append_nil]) (fun _ h ↦ h.elim) (fun _ h ↦ h) hks
    fun _ _ _ _ h ↦ h
  rw [List.append_nil] at hC
  exact ⟨⟨h1.trans hpc.2, σ, hC⟩, hsv.1⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores
