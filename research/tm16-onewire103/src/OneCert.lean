import OneLocal
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
namespace QuickStream.Wire
def wInk := [false,false,false,true,true,false,false]
def wHead := [true,true,false,false,true,false,false,true]
def wRead := [false,false,false,false,false,true,true,false,true,false]
def inkTest (l : List Letter) : Bool := ((l.drop 1).map wr == wInk) == event l 6
def headTest (l : List Letter) : Bool := ((l.drop 1).map mv == wHead) == event l 4
def readTest (l : List Letter) : Bool := (l.map rd == wRead) == event l 8
theorem inkCert : certified 8 inkTest := by unfold certified;decide +kernel
theorem headCert : certified 9 headTest := by unfold certified;decide +kernel
theorem readCert : certified 10 readTest := by unfold certified;decide +kernel
def wShort := [false,false,false,false,true,true,false,false]
def shortTest (l : List Letter) : Bool := !((l.drop 4).map rd == wShort) || event l 3
set_option maxHeartbeats 19000000 in
theorem shortCert : certified 12 shortTest := by unfold certified;decide +kernel
end QuickStream.Wire
#print axioms QuickStream.Wire.inkCert
#print axioms QuickStream.Wire.headCert
#print axioms QuickStream.Wire.readCert
#print axioms QuickStream.Wire.shortCert
