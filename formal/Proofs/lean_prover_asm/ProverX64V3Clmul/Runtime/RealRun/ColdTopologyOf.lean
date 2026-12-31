module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.CTopology
public import ProverX64V3Clmul.Runtime.ColdSetups

/-!
# `ColdTopology` from the checks of C12.07

Apart from `Rows/CTopology.lean`, so that the real-run program does not import the setup's proofs.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit

public section

/-- **`ColdTopology` from its checks**, `TopoImage` and the runtime's invariant given. -/
theorem coldTopology_of [Host] {R : Rec} {s : Stop} {rt : Runtime} {S : Nat}
    (hrt : rtPreB R s S = true) (hinv : rt.Inv (s.σT R (topoTl s.tbOf)) s.data.dmem) (hmain : decide ((s.σ R).tls 0 = s.tbOf) = true)
    (hm : mappedAtB s (addrOf topologyLabel) 24 = true) (hnw : noWrapB (addrOf topologyLabel) 24 = true)
    (ho : ownedOffTB R s (topoTl s.tbOf) S (addrOf topologyLabel) 24 = true) (hr : regionsApartB [(addrOf topologyLabel, 24)] hrkReads = true)
    (hg : gotApartB (addrOf topologyLabel) 24 = true) (hf : wordAtB s (addrOf topologyLabel + 16#64) 4 3 = true)
    (hst : staticsReadyB R s (topoTl s.tbOf) S (topoStatics s.tbOf) ((addrOf topologyLabel, 24) :: hrkReads) = true)
    (hk : staticsReadyB R s (topoTl s.tbOf) S (topoKeptStatics s.tbOf) ((addrOf topologyLabel, 24) :: topoStatics s.tbOf) = true)
    (hsu : stdUsableB s s.tbOf = true)
    (hv : onceVtableB R s (topoTl s.tbOf) S topoOnceVtableLabel topoOnceClosureLabel (addrOf topologyLabel + 16#64) = true)
    (hrd : randomInitB R s (topoTl s.tbOf) S = true) (himg : TopoImage S (s.σT R (topoTl s.tbOf)) s.tbOf s.data)
    (he : onceErrnoB s S = true) (hea : apartB (addrOf topologyLabel) 24 (gotAddr "__errno_location") 8 = true)
    (hdf : dfB s = true) (hal : decide ((s.reg .rsp).toNat % 16 = 8) = true) :
    ColdTopology rt S s.tbOf (s.σT R (topoTl s.tbOf)) s.data where
  rt := rtPreT_of hrt hinv
  main := of_decide_eq_true hmain
  mapped := mappedAt_of hm
  noWrap := noWrap_of hnw
  off := topoOff_of ho hr
  got := gotApart_of hg
  fresh := wordAt_of hf
  statics := by
    rw [show (s.σT R (topoTl s.tbOf)).tls 0 = s.tbOf from of_decide_eq_true hmain]
    refine staticsReady_of ?_ hst
    intro p hp
    exact regions_cons hp
  kept := by
    rw [show (s.σT R (topoTl s.tbOf)).tls 0 = s.tbOf from of_decide_eq_true hmain]
    refine staticsReady_of ?_ hk
    intro p hp
    exact regions_cons hp
  std := by rw [show (s.σT R (topoTl s.tbOf)).tls 0 = s.tbOf from of_decide_eq_true hmain]; exact stdUsable_of hsu
  vtable := onceVtable_of hv
  random := randomInit_of hrd
  image := by rw [show (s.σT R (topoTl s.tbOf)).tls 0 = s.tbOf from of_decide_eq_true hmain]; exact himg
  errno := onceErrno_of he
  errnoOff := apart_of hea
  df := df_of hdf
  align := by simpa [Stop.rsp_data] using hal

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
