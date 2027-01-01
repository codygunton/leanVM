module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Contract
public import ProverAsm.Runtime.X64.Topology.PerfCores.ReadErr
public import ProverAsm.Runtime.X64.Topology.PerfCores.SetFree
public import ProverAsm.Runtime.X64.Topology.PerfCores.Tail

/-!
# `perf_cores`: the join (x86-64)

`perf_cores_of_segments`: `PerfCoresIn TopoStop` from the function's segments (`Segments`) and the contracts of the calls in
the rest. The run: the cgroup file (`read`, `fold`), its quota (`quota`), the CPUs' count (`count_run`), the status
(`status`, `key`), the CPU list (`list_run`), the siblings (`siblings`), the set freed (`set_end`).
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym (addr_add)
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open ProverAsm.Runtime.Topo.HashSet.Rehash (TabMem tabBlk oldAt)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code)

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L L' : List Blk} {m0 m : MachineData}
  {ex : List (Nat × BitVec 64)} {st : MachineState}

/-- The state with its blocks in another order. -/
theorem Cr.perm {d : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) (hL : L.Perm L') : Cr rt S σ0 tb R m0 d σ L' ex m :=
  ⟨h.body.leak (tk := []) hL, h.fr, h.rnd⟩

/-- **The set before the first insert**, from the list's end. -/
theorem siblings_start {sp sc cnt c0 k0 k1 cap q : BitVec 64} (hpc : st.pc = Host.addrOf (k + 2374)) (hc : CountOk cnt)
    (hC : Cr rt S σ0 tb R m0 8 σ (wordsBlk q cap.toNat ++ bufBlk sp sc.toNat) ((88, reg st.data .rsi) :: (72, cap) ::
      (80, q) :: listW sp cnt sc c0 0#64 0#64 0#64 k0 k1) st.data) (hle : (reg st.data .rsi).toNat ≤ cap.toNat) :
    SiblingsStart rt S k σ0 tb R m0 st := by
  have w : ∀ o x, (o, x) ∈ listW sp cnt sc c0 0#64 0#64 0#64 k0 k1 →
      WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 x.toNat := fun o x hx ↦
    hC.fr.saved (o, x) (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx))))
  obtain ⟨h1, h2, h3⟩ := empty_set (d := st.data.dmem) (a := setAddr m0) (ctrl := c0) (w 328 c0 (by simp [listW]))
    (by rw [addr_add]; exact w 336 0#64 (by simp [listW])) (by rw [addr_add]; exact w 344 0#64 (by simp [listW]))
    (by rw [addr_add]; exact w 352 0#64 (by simp [listW]))
  refine ⟨sp, sc, cnt, cap, q, hpc, ⟨σ, c0, Topo.fresh 0, ?_, h1, h2⟩, hle, hc⟩
  rw [h3, show setBlk c0 (Topo.fresh 0) = [] from ite_eq_left rfl]
  refine hC.withFr (hC.fr.sub fun x hx ↦ ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [listW]

/-- **The end**: the CPUs' list, the set and the status are freed; the count is the lesser of the set's and the
CPUs'. -/
theorem set_end (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hR : σ0.live.Perm ([] ++ R)) {sp sc cnt cap q : BitVec 64} (hpc : st.pc = Host.addrOf (k + 2605))
    (h : SetHeld rt S σ0 tb R m0 (wordsBlk q cap.toNat ++ bufBlk sp sc.toNat) [(56, sp), (64, cnt), (104, sc)] st.data)
    (hc : CountOk cnt) (hbx : reg st.data .rbx = q) (h13 : reg st.data .r13 = cap) :
    Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := by
  obtain ⟨σ, ctrl, t, hC, hin, hok⟩ := h
  have hlt : ∀ {a : BitVec 64} {v : Nat}, WordAt st.data.dmem a 8 v → (BitVec.ofNat 64 v).toNat = v := fun {a v} hw ↦ by
    have hv : v < 2 ^ 64 := by
      rw [← hw.2]
      exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have hmlt : t.mask < 2 ^ 64 := by
    rw [← hin.mask.2]
    exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  have w8 : WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 336) 8 (BitVec.ofNat 64 t.mask).toNat := by
    rw [hlt hin.mask]
    have := hin.mask
    rwa [addr_add] at this
  have w24 : WordAt st.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 352) 8 (BitVec.ofNat 64 t.items).toNat := by
    rw [hlt hin.items]
    have := hin.items
    rwa [addr_add] at this
  -- The set's words are kept words of the frame from here.
  have hC1 := (hC.withFr (((hC.fr.add w24).add w8).add (o := 328) (x := ctrl) hin.ptr)).perm
    (L' := wordsBlk q cap.toNat ++ (strB t t.fullList ++ (setBlk ctrl t ++ bufBlk sp sc.toNat))) (by
      have h := (List.perm_append_comm (l₁ := strB t t.fullList ++ setBlk ctrl t)
        (l₂ := wordsBlk q cap.toNat)).append_right (bufBlk sp sc.toNat)
      simpa only [List.append_assoc] using h)
  have ms : ∀ lim, missOk ([328, 336, 352, 56, 64, 104] ++ pu.map (·.2) ++ [fsz]) lim = true →
      missOk (kept [(328, ctrl), (336, BitVec.ofNat 64 t.mask), (352, BitVec.ofNat 64 t.items), (56, sp), (64, cnt),
        (104, sc)]) lim = true := fun _ h ↦ h
  have ks : keptOk [(328, ctrl), (336, BitVec.ofNat 64 t.mask), (352, BitVec.ofNat 64 t.items), (56, sp), (64, cnt),
      (104, sc)] = true := by
    show ([328, 336, 352, 56, 64, 104] ++ pu.map Prod.snd ++ [fsz]).all
      (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true
    decide +kernel
  refine Eventually.bind (e2605_run hp hfr he hS (ms _ (by decide +kernel)) ks (ms _ (by decide +kernel)) hC1 hbx (by
    rw [h13]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ BitVec.eq_of_toNat_eq h⟩) hpc) fun st1 ⟨⟨g1, σ1, hC2⟩, g2⟩ ↦ ?_
  refine Eventually.bind (e2612_run hp hfr he hS (ctrl := ctrl) (t := t) (by simp) (by simp) (by simp) ks
    (ms _ (by decide +kernel)) (ms _ (by decide +kernel)) hok hmlt (fun h0 ↦ (hin.tab h0).align) (fun h0 ↦ ?_) hC2 g1)
    fun st2 ⟨g3, _, σ2, hC3⟩ ↦ ?_
  · have hT : Tb ctrl t [tabBlk (oldAt ctrl t) (t.mask + 1)] :=
      ⟨hok, hok.small.resolve_left h0, (hin.tab h0).align, List.mem_singleton_self _⟩
    refine (tabMem_of_at (hin.tab h0)).agree fun o ho ↦ g2 (tabBlk (oldAt ctrl t) (t.mask + 1)) ?_ o ho
    rw [hT.setBlk_eq]
    exact List.mem_append_right _ List.mem_cons_self
  · exact e2667_run hp hfr he hS (sp := sp) (sc := sc) (cnt := cnt) (by simp) (by simp) (by simp)
      (ms _ (by decide +kernel)) ks hC3 hR hc.1 hc.2 g3

/-- **The CPU list and what follows**, from its first part. -/
theorem list_end (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hre : ReserveUsizeSpec rt S') (hs : Segments rt S k tb)
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hR : σ0.live.Perm ([] ++ R))
    {sp sc cnt c0 k0 k1 A : BitVec 64} {n : Nat} (hc : CountOk cnt)
    (h : AtPart rt S k σ0 tb R m0 (listW sp cnt sc c0 0#64 0#64 0#64 k0 k1) (bufBlk sp sc.toNat) A n 0 st) :
    Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := by
  refine Eventually.bind (list_run hp hre he hS ⟨_, _, _, _, _, _, _, _, _, rfl⟩ h) fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpc, σ, cap, q, hC, hle⟩ | ⟨hpc, σ, cap, q, hC, hdi⟩ | h1
  · refine Eventually.bind (hs.siblings σ0 R m0 he hR st1 (siblings_start hpc hc hC hle)) fun st2 h2 ↦ ?_
    rcases h2 with ⟨sp', sc', cnt', cap', q', g1, g2, g3, g4, g5⟩ | h2
    · exact set_end hp hfr he hS hR g1 g2 g3 g4 g5
    · exact .done _ (.inr h2)
  · have ms : ∀ lim, missOk ([72, 80, 56, 64, 104, 328, 336, 344, 352, 360, 368] ++ pu.map (·.2) ++ [fsz]) lim = true →
        missOk (kept ((72, cap) :: (80, q) :: listW sp cnt sc c0 0#64 0#64 0#64 k0 k1)) lim = true := fun _ h ↦ h
    have ks : keptOk ((72, cap) :: (80, q) :: listW sp cnt sc c0 0#64 0#64 0#64 k0 k1) = true := by
      show ([72, 80, 56, 64, 104, 328, 336, 344, 352, 360, 368] ++ pu.map Prod.snd ++ [fsz]).all
        (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true
      decide +kernel
    exact e1333_run hp hfr he hS (sp := sp) (sc := sc) (cnt := cnt) (by simp [listW]) (by simp [listW])
      (by simp [listW]) (by simp [listW]) (by simp) (ms _ (by decide +kernel)) ks (ms _ (by decide +kernel)) hC hR hdi
      hc.1 hc.2 hpc
  · exact .done _ (.inr h1)

/-- **From the count**, at `637`. -/
theorem count_end' (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hre : ReserveUsizeSpec rt S') (hs : Segments rt S k tb)
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hR : σ0.live.Perm ([] ++ R)) (h : Counted rt S k σ0 tb R m0 st) :
    Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := by
  refine Eventually.bind (hs.status σ0 R m0 he hR st h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨⟨hpc, σ, hC⟩, hc⟩ | h1
  · refine Eventually.bind (hs.key σ0 R m0 he hR st1 h1) fun st2 h2 ↦ ?_
    rcases h2 with ⟨sp, sc, cnt, c0, k0, k1, A, n, hc, h2⟩ | ⟨sp, sc, cnt, ⟨hpc, σ, hC⟩, hc, hsi⟩ | h2
    · exact list_end hp hfr hre hs he hS hR hc h2
    · exact e1395_run hp hfr he hS (sp := sp) (sc := sc) (cnt := cnt) (by simp) (by simp) hC hR hsi hc.1 hc.2 hpc
    · exact .done _ (.inr h2)
  · exact e1402_run hp he (by omega) hC hR hc.1 hc.2 hpc
  · exact .done _ (.inr h1)

end

/-- **`perf_cores`, from its segments.** -/
theorem perf_cores_of_segments [Host] {rt : Runtime} {S S' k : Nat} {tb e : BitVec 64} (hp : NativeRustcX64.Placed code k)
    (hfr : FreeSpec rt S') (hcl : CloseSpec rt S') (hes : ErrnoLocationSpec rt S' e) (hsy : SysconfSpec rt S')
    (haf : SchedGetaffinitySpec rt S') (hre : ReserveUsizeSpec rt S') (hS : fsz + S' ≤ S) (hs : Segments rt S k tb) :
    PerfCoresIn (TopoOut rt) rt S tb := by
  rintro σ0 m0 ⟨h1, h2⟩
  have he : Ent rt S σ0 tb m0 := ⟨h1, h2⟩
  have hR : σ0.live.Perm ([] ++ σ0.live) := .refl _
  have hS1 : fsz ≤ S := by omega
  have quota : ∀ {st : MachineState}, BufOnly rt S k σ0 tb σ0.live m0 526 st →
      Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := fun ⟨_, _, hpc, _, hC⟩ ↦
    Eventually.bind (count_run hp hes hsy haf hfr he hS hC hpc) fun _ h ↦
      Or.elim h (count_end' hp hfr hre hs he hS hR) fun h ↦ .done _ (.inr h)
  have none : ∀ {st : MachineState}, BufOnly rt S k σ0 tb σ0.live m0 524 st →
      Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := fun h ↦
    Eventually.bind (e524_run hp he hS1 h) fun _ h ↦ quota h
  rw [show Kraken.label! perfCoresLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  show Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) _
  refine Eventually.bind (hs.read σ0 σ0.live m0 he hR _ ⟨rfl, rfl⟩) fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨h1, hd⟩ | h1 | h1
  · refine Eventually.bind (hs.fold σ0 σ0.live m0 he hR st1 h1) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2 | h2
    · refine Eventually.bind (hs.quota σ0 σ0.live m0 he hR st2 h2) fun st3 h3 ↦ ?_
      rcases h3 with h3 | h3
      · exact quota h3
      · exact .done _ (.inr h3)
    · exact none h2
    · exact .done _ (.inr h2)
  · exact Eventually.bind (e511_run hp hcl he hS h1 hd) fun _ h ↦ Or.elim h quota fun h ↦ .done _ (.inr h)
  · exact none h1
  · exact .done _ (.inr h1)

end

end ProverAsm.Runtime.Topo.PerfCores
